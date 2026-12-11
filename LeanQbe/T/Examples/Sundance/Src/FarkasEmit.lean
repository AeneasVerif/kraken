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
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
public import LeanQbe.T.Examples.Sundance.Src.LraSimplex
public import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.Alloc.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.FarkasEmit`: `ORD1` / `LFK1` / B&B Witness Emitter & Core LIRA C API (`P1-5`)

Data-pure, acyclic `C0++` (`0` recursion, `0` stack `alloca`, `<= 6` args per function):
1. **Difference-Logic `ORD1` (`0x3144524F`) Serializer**: detects pure `x_u - x_v <= k` negative
   cycles (`cert_len = 0`), tightening integer strict `<` bounds and pre-verifying exact `n_vars`
   Bellman-Ford relaxation passes (`StepOp.subLfk = 0x0084`, `flags = 1`).
2. **General `LFK1` (`0x314B464C`) Farkas Serializer**: computes exact positive denominator `lcm`
   via `Std.BigNum` (`bi_gcd`/`bi_divmod`/`bi_mul`), reduces integer Farkas multipliers to coprime
   form, appends homogenizing `(-1)*x_0 < 0` (`x_0 = 1`) when constant sum `C > 0`, and selects
   `flags = 0` (`i64`/`i128` fast path) when `|w_h| < 2^63` or `flags = 1` (`BigNum` limbs).
3. **Pruned B&B Split-Tree & `CPCP` (`0x50435043`) Certificate Emitter**: serializes post-order
   24-byte `BbTreeNode[]` + leaf `LFK1` payloads + `vmap` tables + `StepOp.assume` (`0x0001`) /
   `StepOp.subLfk` (`0x0084`) / `StepOp.subLia` (`0x0087`, `flags = 0`).
4. **Programmatic C API (`sundanceLiraCoreMod`)**: links `Std.Alloc` (`27` fns) + `Std.BigNum`
   (`44` fns) + `LiraTableau`/`LraSimplex`/`LiraBb`/`FarkasEmit` including
   `sundance_lira_add_hyp_bignum` and `sundance_lira_get_model_bignum` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.FarkasEmit

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb

@[expose] public section

cpp0_header! "sundance_p1_5_farkas.hpp" "
#ifndef SUNDANCE_P1_5_FARKAS_HPP
#define SUNDANCE_P1_5_FARKAS_HPP

#include \"sundance_p1_5_bb.hpp\"

namespace sundance::lira {

static constexpr u64 LFK1_MAGIC64     = 0x314B464CULL;
static constexpr u64 ORD1_MAGIC64     = 0x3144524FULL;
static constexpr u64 LIA1_PROB_MAGIC64 = 0x3141494CULL;
static constexpr u64 LIA1_CERT_MAGIC64 = 0x4341494CULL;
static constexpr u64 LIA_OP_FARKAS    = 1ULL;
static constexpr u64 LIA_OP_CEIL_DIV  = 2ULL;
static constexpr u64 LIA_OP_DVD_COMB  = 3ULL;
static constexpr u64 LIA_OP_DVD_TIGHT = 4ULL;
static constexpr u64 LIA_OP_BRANCH    = 5ULL;
static constexpr u64 LIA_OP_UNSAT     = 6ULL;
static constexpr u32 CPCP_MAGIC32     = 0x50435043u;
static constexpr u32 CPCP_VERSION32   = 1u;

static constexpr u32 STEP_OP_ASSUME   = 0x0001u;
static constexpr u32 STEP_OP_SUB_LRAT = 0x0083u;
static constexpr u32 STEP_OP_SUB_LFK  = 0x0084u;
static constexpr u32 STEP_OP_SUB_LIA  = 0x0087u;
static constexpr u32 LRMD_MAGIC32     = 0x444D524Cu;
static constexpr u32 SCPR_MAGIC32     = 0x52504353u;

static constexpr u32 WIT_KIND_ORD1    = 1u;
static constexpr u32 WIT_KIND_LFK1    = 2u;
static constexpr u32 WIT_KIND_BB_LIA  = 3u;

struct LiraStepEmitReq {
  const u64 *prob_lits; const u32 *var_tid_map;
  u32 aux_base_off, allow_ord1, arith_sort, n_prob_lits;
};
struct Lia1Out { u8 *dst; u64 cap; u64 pos; u32 mode; u32 err; };
_Static_assert(sizeof(Lia1Out) == 32, \"Lia1Out must be 32B\");
struct LiraCpcpCloseReq {
  const u32 *var_to_tid, *cl_off, *cl_len; const i32 *cl_lits;
  const u32 *step_words; const u8 *pre_aux;
  u32 false_tid, n_vars, n_clauses, n_steps, n_step_words, pre_aux_len;
};

static inline u32 rd_u32_le(const u8 *p) {
  return static_cast<u32>(p[0]) | (static_cast<u32>(p[1]) << 8u) |
         (static_cast<u32>(p[2]) << 16u) | (static_cast<u32>(p[3]) << 24u);
}
static inline void wr_u32_le(u8 *p, u32 v) {
  p[0] = static_cast<u8>(v & 0xFFu);         p[1] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[2] = static_cast<u8>((v >> 16u) & 0xFFu); p[3] = static_cast<u8>((v >> 24u) & 0xFFu);
}
static inline void wr_u64_le(u8 *p, u64 v) {
  wr_u32_le(p, static_cast<u32>(v & 0xFFFFFFFFULL));
  wr_u32_le(p + 4ULL, static_cast<u32>(v >> 32ULL));
}
static inline u64 align8_up(u64 x) { return (x + 7ULL) & (~7ULL); }

bool bi_to_i64_word(BiPool *pool, u64 bi, u64 *scr2);
static inline bool lia1_check_i52(BiPool *pool, u64 bi, u64 *scr2) {
  if (bi == BI_ZERO) { scr2[1u] = 0ULL; return true; }
  if (bi_limb_len(pool, bi) > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(pool, bi, scr2);
  u64 mag = scr2[0u];
  if ((hdr >> 1ULL) > 1ULL || mag >= 0x10000000000000ULL) { return false; }
  scr2[1u] = ((hdr & 1ULL) != 0ULL) ? (0ULL - mag) : mag;
  return true;
}
u64 farkas_try_emit_ord1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                         u32 n_entries, u8 *dst, u64 dst_cap);
u64 farkas_emit_lfk1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                     u32 n_entries, u8 *dst, u64 dst_cap, u32 *out_meta3);
u64 farkas_emit_witness_bundle(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u64 farkas_emit_cpcp_cert(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1);
void lia1_put_int(Lia1Out *o, BiPool *pool, u64 bi, u64 *scr);
u64 lia1_hyp_coeff_gcd(const LiraTableau *tab, u32 hid);
void lia1_emit_ceildiv2_ops(Lia1Out *o, const LiraTableau *tab,
                            u64 h01, u64 f01, u64 base_id);
u32 lia1_clear_weights(BiPool *pool, const BigRat *ws, const u32 *hids,
                       u32 ne, u32 *out_hids, u64 *out_wbi);
u64 lia1_finish_step_aux(const LiraTableau *tab, u64 lp_and_lc,
                         u8 *aux_dst, u64 aux_cap, const LiraStepEmitReq *req, u32 *out_step6);
u64 lia1_emit_prob(LiraTableau *tab, const u32 *act_hyps, u32 m,
                   const LiraStepEmitReq *req, u8 *dst, u64 dst_cap);
void lia1_emit_farkas_op(Lia1Out *o, BiPool *pool, u64 out_kind,
                         const u32 *fids, const u64 *w_bi, u32 k);
void lia1_emit_dvd1_op(Lia1Out *o, BiPool *pool, u64 g_div, u64 eq_id);
u64 farkas_emit_lia1_gcd(LiraBbState *bb, u8 *aux_dst, u64 aux_cap,
                         const LiraStepEmitReq *req, u32 *out_step6);
u64 farkas_emit_lia1_bb(LiraBbState *bb, u8 *aux_dst, u64 aux_cap,
                        const LiraStepEmitReq *req, u32 *out_step6);

extern \"C\" {
u64 sundance_lira_ctx_new(u8 *pool_buf, u64 pool_cap, u32 max_depth, u32 max_nodes, u32 max_pivots);
void sundance_lira_enable_cutsat(u64 ctx_h, u32 en);
u64 sundance_lira_get_pool(u64 ctx_h); u32 sundance_lira_ensure_pool(u64 ctx_h, u64 min_free);
u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared);
void sundance_lira_mark_var_vmap(u64 ctx_h, u32 var_id);
u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 k, i64 c0, const u32 *v, const i64 *c, u32 nt);
u32 sundance_lira_add_hyp_bignum(u64 ctx_h, u32 k, u64 c0, const u32 *v, const u64 *c, u32 nt);
void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid);
void sundance_lira_set_hyp_assert(u64 ctx_h, u32 hyp_id, u32 assert_idx, u32 dag_tid);
void sundance_lira_set_cpcp_prob(u64 ctx_h, u32 c, const u64 *pl, u32 npl, u32 req_pl);
u32 sundance_lira_get_bb_split_mags(u64 ctx_h, u64 *out_mags, u32 max_mags);
u32 sundance_lira_eq_elim(u64 ctx_h, u32 eq_hyp_id);
u32 sundance_lira_push(u64 ctx_h); void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl);
u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id);
u64 sundance_lira_check_lra(u64 ctx_h); u64 sundance_lira_check_lira(u64 ctx_h);
u32 sundance_lira_get_model_i64(u64 ctx_h, u32 var_id, i64 *out_nd2);
u32 sundance_lira_get_model_bignum(u64 ctx_h, u32 var_id, u64 *out_nd2);
u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits);
u32 sundance_lira_no_discover(u64 ctx_h, u32 *out_pairs_uv, u32 max_pairs);
u32 sundance_lira_no_implied_eq(u64 ctx_h, u32 u_var, u32 v_var);
u32 sundance_lira_no_trichotomy(u64 ctx_h, u32 u_var, u32 v_var, u32 *out_hyps3);
u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u64 sundance_lira_emit_cpcp_cert(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u64 sundance_lira_emit_step_aux(u64 ctx_h, u8 *ad, u64 ac, const LiraStepEmitReq *r, u32 *o6);
u32 sundance_lira_get_bb_node(u64 ctx_h, u32 node_idx, u32 *out_info5, u64 *out_mag);
u64 sundance_lira_emit_bb_leaf_aux(u64 h, u32 li, u8 *ad, u64 ac, const LiraStepEmitReq *r, u32 *o);
u32 sundance_lira_unpack_rat_limbs(u64 h, const BigRat *v, u64 *nd, u64 *dd, u32 cl, u32 *om3);
u64 sundance_lira_close_cpcp_lrat(C0Heap *h, const LiraCpcpCloseReq *req, u8 *out_c, u64 out_cap);
u64 sundance_lira_write_rat_entry(u64 ctx_h, u32 sym_and_sort, const BigRat *v, u8 *dst, u64 cap);
u32 sundance_lira_get_conf_big_sum(u64 ctx_h, u32 *out_vtids, i64 *out_w, u32 max_v, i64 *out_ble);
u32 sundance_lira_subst_conf_taut(u64 ctx_h, u32 taut_hid);
}
} // namespace sundance::lira
#endif
"

cpp0_decl! (wf := true, prune_inline := true) farkas_emit_core "
#include \"sundance_p1_5_farkas.hpp\"
namespace sundance::lira {

bool bi_to_i64_word(BiPool *pool, u64 bi, u64 *scr2) {
  if (bi == BI_ZERO) { scr2[1u] = 0ULL; return true; }
  if (bi_limb_len(pool, bi) > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(pool, bi, scr2); u64 mag = scr2[0u];
  if (mag > 0x7FFFFFFFFFFFFFFFULL) { return false; }
  scr2[1u] = ((hdr & 1ULL) != 0ULL) ? (0ULL - mag) : mag; return true;
}

static inline u32 intern_compact_vid(u32 *vmap, u32 *n_mapped, u32 cap_map, u32 raw_v) {
  for (u32 i = 0u; i < *n_mapped; i = i + 1u) { if (vmap[i] == raw_v) { return i; } }
  if (*n_mapped >= cap_map) { return LIRA_NONE; }
  u32 idx = *n_mapped; vmap[idx] = raw_v; *n_mapped = idx + 1u; return idx;
}

static inline bool ord1_sim_bellman_ford(const u64 *edges, u32 n_vars, u32 n_edges, u64 *dist) {
  if (n_vars == 0u || n_edges == 0u) { return false; }
  for (u32 i = 0u; i < n_vars; i = i + 1u) { dist[i] = 0ULL; }
  for (u32 pass = 0u; pass < n_vars; pass = pass + 1u) {
    u32 changed = 0u;
    for (u32 e = 0u; e < n_edges; e = e + 1u) {
      u64 uv = edges[2u * e]; u64 k = edges[2u * e + 1u];
      u32 u = static_cast<u32>(uv & 0xFFFFFFFFULL); u32 v = static_cast<u32>(uv >> 32ULL);
      u64 dv = dist[v]; u64 du = dist[u]; u64 s = dv + k;
      if ((((dv ^ s) & (k ^ s)) >> 63ULL) != 0ULL) { return false; }
      if (static_cast<i64>(s) < static_cast<i64>(du)) { dist[u] = s; changed = 1u; }
    }
    if (changed != 1u) { return false; }
  }
  return true;
}

u64 farkas_try_emit_ord1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                         u32 n_entries, u8 *dst, u64 dst_cap) {
  if (n_entries == 0u || n_entries > 4096u) { return 0ULL; }
  BiPool *pool = tab->pool;
  u64 need_m = static_cast<u64>(tab->n_vars) + 2ULL * static_cast<u64>(n_entries) + 32ULL;
  if (need_m > 0x0FFFFFFFULL || !lira_tab_ensure_merge(tab, static_cast<u32>(need_m)) ||
      tab->cap_merge < static_cast<u32>(need_m)) { return 0ULL; }
  u32 vmap_cap = tab->cap_merge; u32 *vmap = tab->merge_cols2;
  u32 *n_ord_ptr = &tab->col_snap[0u]; *n_ord_ptr = 0u;
  u32 zero_raw = tab->n_vars + 7u;
  u64 *edge_buf = reinterpret_cast<u64 *>(tab->merge_rats);
  u64 *dist_buf = reinterpret_cast<u64 *>(tab->merge_rats2);
  u32 n_edges = 0u;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    if (hyp_ids[i] >= tab->n_hyps) { return 0ULL; }
    LiraHyp *h = &tab->hyps[hyp_ids[i]];
    if (h->orig_n_terms == 0u || h->orig_n_terms > 2u) { return 0ULL; }
    if (!bi_to_i64_word(pool, h->orig_const_bi, tab->limb_scr)) { return 0ULL; }
    i64 c0 = static_cast<i64>(tab->limb_scr[1u]);
    if (c0 > (1LL << 46) || c0 < -(1LL << 46)) { return 0ULL; }
    u32 raw_u = LIRA_NONE; u32 raw_v = LIRA_NONE; bool both_int = false;
    u32 toff = h->orig_term_off;
    if (h->orig_n_terms == 2u) {
      u32 v0 = tab->hyp_vars[toff]; u32 v1 = tab->hyp_vars[toff + 1u];
      if (v0 >= tab->n_vars || v1 >= tab->n_vars) { return 0ULL; }
      u64 c_a = tab->hyp_coeffs[toff]; u64 c_b = tab->hyp_coeffs[toff + 1u];
      if (c_a == BI_ONE && c_b == BI_NEG_ONE) { raw_u = v0; raw_v = v1; }
      else if (c_a == BI_NEG_ONE && c_b == BI_ONE) { raw_u = v1; raw_v = v0; }
      else { return 0ULL; }
      both_int = (tab->var_is_int[v0] != 0u) && (tab->var_is_int[v1] != 0u);
    } else {
      u32 v0 = tab->hyp_vars[toff]; u64 c_a = tab->hyp_coeffs[toff];
      if (v0 >= tab->n_vars) { return 0ULL; }
      if (c_a == BI_ONE) { raw_u = v0; raw_v = zero_raw; }
      else if (c_a == BI_NEG_ONE) { raw_u = zero_raw; raw_v = v0; }
      else { return 0ULL; }
      both_int = (tab->var_is_int[v0] != 0u);
    }
    i64 k_val = 0;
    if (h->kind == HYP_EQ) {
      if (br_is_neg(pool, &weights[i])) { u32 t = raw_u; raw_u = raw_v; raw_v = t; k_val = c0; }
      else { k_val = -c0; }
    } else if (h->kind == HYP_LT && both_int) { k_val = -c0 - 1; }
    else { k_val = -c0; }
    u32 cu = intern_compact_vid(vmap, n_ord_ptr, vmap_cap, raw_u);
    u32 cv = intern_compact_vid(vmap, n_ord_ptr, vmap_cap, raw_v);
    if (cu == LIRA_NONE || cv == LIRA_NONE) { return 0ULL; }
    edge_buf[2u * n_edges] = static_cast<u64>(cu) | (static_cast<u64>(cv) << 32ULL);
    edge_buf[2u * n_edges + 1u] = static_cast<u64>(k_val);
    n_edges = n_edges + 1u;
  }
  u32 n_ord_vars = *n_ord_ptr;
  if (n_edges == 0u || !ord1_sim_bellman_ford(edge_buf, n_ord_vars, n_edges, dist_buf)) {
    return 0ULL;
  }
  bool ord_real = (tab->is_inexact != 0u);
  for (u32 ov = 0u; ov < n_ord_vars; ov = ov + 1u) {
    u32 rv = vmap[ov];
    if (rv < tab->n_vars && tab->var_is_int[rv] == 0u) { ord_real = true; }
  }
  for (u32 rv = 0u; rv < tab->n_vars; rv = rv + 1u) {
    if (tab->var_is_shared[rv] == 2u && tab->var_dag_tid[rv] != LIRA_NONE &&
        (tab->var_is_int[rv] != 0u || ord_real)) {
      if (intern_compact_vid(vmap, n_ord_ptr, vmap_cap, rv) == LIRA_NONE) { return 0ULL; }
    }
  }
  n_ord_vars = *n_ord_ptr;
  if (n_ord_vars == 0u || n_ord_vars > vmap_cap || n_ord_vars > 0x100000u) { return 0ULL; }
  u64 need_bytes = (2ULL + 2ULL * static_cast<u64>(n_edges)) * 8ULL;
  if (need_bytes > dst_cap) { return 0ULL; }
  wr_u64_le(dst, ORD1_MAGIC64 | (static_cast<u64>(n_ord_vars) << 32ULL));
  wr_u64_le(dst + 8ULL, static_cast<u64>(n_edges));
  for (u32 e = 0u; e < n_edges; e = e + 1u) {
    wr_u64_le(dst + 16ULL + static_cast<u64>(e) * 16ULL, edge_buf[2u * e]);
    wr_u64_le(dst + 24ULL + static_cast<u64>(e) * 16ULL, edge_buf[2u * e + 1u]);
  }
  return need_bytes;
}

// Emits LFK1 prob followed immediately by LFK1 cert into `dst`.
// Writes [prob_bytes, cert_bytes, lfk_flags] into `out_meta3` and returns prob_bytes + cert_bytes.
u64 farkas_emit_lfk1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                     u32 n_entries, u8 *dst, u64 dst_cap, u32 *out_meta3) {
  u64 ulen = farkas_try_emit_unit_lfk1(tab, hyp_ids, weights, n_entries, dst, dst_cap);
  if (ulen != 0ULL) {
    out_meta3[0u] = tab->idl_lfk_meta[0u]; out_meta3[1u] = tab->idl_lfk_meta[1u];
    out_meta3[2u] = tab->idl_lfk_meta[2u]; return ulen; }
  u64 need_m = static_cast<u64>(tab->n_vars) + static_cast<u64>(n_entries) + 16ULL;
  if (n_entries == 0u || need_m > 0x0FFFFFFFULL || !lira_ensure_bipool(tab, 4096ULL) ||
      !lira_tab_ensure_merge(tab, static_cast<u32>(need_m)) ||
      tab->cap_merge < static_cast<u32>(need_m)) { return 0ULL; }
  BiPool *pool = tab->pool;
  u32 *act_hyps = tab->merge_cols; u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 m = 0u; u64 lcm_den = BI_ONE;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    act_hyps[m] = hyp_ids[i]; u64 d = weights[i].den;
    u64 g = bi_gcd(pool, lcm_den, d);
    u64 dq = (g == BI_OOM) ? BI_OOM : bi_divmod(pool, d, g, nullptr);
    lcm_den = (dq == BI_OOM) ? BI_OOM : bi_mul(pool, lcm_den, dq);
    if (lcm_den == BI_OOM) { return 0ULL; }
    m = m + 1u;
  }
  if (m == 0u) { return 0ULL; }
  u64 g_all = BI_ZERO; u32 wi_pos = 0u;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    u64 scale = bi_divmod(pool, lcm_den, weights[i].den, nullptr);
    u64 wb = (scale == BI_OOM) ? BI_OOM : bi_mul(pool, weights[i].num, scale);
    if (wb == BI_OOM) { return 0ULL; }
    w_bi[wi_pos] = wb; g_all = bi_gcd(pool, g_all, wb);
    if (g_all == BI_OOM) { return 0ULL; }
    wi_pos = wi_pos + 1u;
  }
  if (g_all != BI_ZERO && g_all != BI_ONE) {
    for (u32 i = 0u; i < m; i = i + 1u) {
      w_bi[i] = bi_divmod(pool, w_bi[i], g_all, nullptr);
      if (w_bi[i] == BI_OOM) { return 0ULL; }
    }
  }
  u64 c_sum = BI_ZERO; bool has_strict = false;
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act_hyps[i] >= tab->n_hyps) { return 0ULL; }
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    if (h->kind != HYP_EQ && bi_is_neg(pool, w_bi[i]) != 0ULL) { return 0ULL; }
    if (h->kind == HYP_LT && w_bi[i] != BI_ZERO) { has_strict = true; }
    u64 pc = bi_mul(pool, w_bi[i], h->orig_const_bi);
    c_sum = (pc == BI_OOM) ? BI_OOM : bi_add(pool, c_sum, pc);
    if (c_sum == BI_OOM) { return 0ULL; }
  }
  if (bi_is_neg(pool, c_sum) != 0ULL) { return 0ULL; }
  bool add_homog = (c_sum != BI_ZERO);
  if (!add_homog && !has_strict) { return 0ULL; }
  u32 n_out_hyps = add_homog ? (m + 1u) : m;
  if (add_homog) { w_bi[m] = c_sum; }
  u32 *vmap = tab->merge_cols2;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) { vmap[v] = LIRA_NONE; }
  u32 lfk_n_vars = 1u; u64 tot_terms = add_homog ? 1ULL : 0ULL;
  bool has_real_v = (tab->is_inexact != 0u);
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act_hyps[i] >= tab->n_hyps) { return 0ULL; }
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    if (h->orig_const_bi != BI_ZERO || h->flags != HYP_FLAG_ORIG) { tot_terms = tot_terms + 1ULL; }
    tot_terms = tot_terms + static_cast<u64>(h->orig_n_terms);
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (rv >= tab->n_vars) { return 0ULL; }
      if (tab->var_is_int[rv] == 0u) { has_real_v = true; }
      if (vmap[rv] == LIRA_NONE) { vmap[rv] = lfk_n_vars; lfk_n_vars = lfk_n_vars + 1u; }
    }
  }
  for (u32 rv = 0u; rv < tab->n_vars && lfk_n_vars < 4096u; rv = rv + 1u) {
    if (tab->var_is_shared[rv] == 2u && vmap[rv] == LIRA_NONE &&
        tab->var_dag_tid[rv] != LIRA_NONE && (tab->var_is_int[rv] != 0u || has_real_v)) {
      vmap[rv] = lfk_n_vars; lfk_n_vars = lfk_n_vars + 1u;
    }
  }
  u64 max_limbs = 1ULL; bool all_i64 = true; u64 bn_cert_words = 2ULL;
  for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
    u64 nl = bi_limb_len(pool, w_bi[i]);
    if (nl > max_limbs) { max_limbs = nl; }
    if (!bi_to_i64_word(pool, w_bi[i], tab->limb_scr)) { all_i64 = false; }
    bn_cert_words = bn_cert_words + 1ULL + ((w_bi[i] == BI_ZERO) ? 0ULL : nl);
  }
  if (max_limbs > 1024ULL) { return 0ULL; }
  u32 lfk_flags = all_i64 ? 0u : 1u;
  u64 prob_bytes = (2ULL + static_cast<u64>(n_out_hyps) + 2ULL * tot_terms) * 8ULL;
  u64 cert_bytes = ((lfk_flags == 0u) ? (2ULL + static_cast<u64>(n_out_hyps))
                                      : bn_cert_words) * 8ULL;
  if (prob_bytes + cert_bytes > dst_cap) { return 0ULL; }
  wr_u64_le(dst + 0ULL, LFK1_MAGIC64 | (static_cast<u64>(lfk_n_vars) << 32ULL));
  wr_u64_le(dst + 8ULL, static_cast<u64>(n_out_hyps) | (tot_terms << 32ULL));
  u64 pos = 16ULL;
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act_hyps[i] >= tab->n_hyps) { return 0ULL; }
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    bool emit_cst = (h->orig_const_bi != BI_ZERO) || (h->flags != HYP_FLAG_ORIG);
    u64 nt = static_cast<u64>(h->orig_n_terms) + (emit_cst ? 1ULL : 0ULL);
    wr_u64_le(dst + pos, static_cast<u64>(h->kind) | (nt << 8ULL)); pos = pos + 8ULL;
    if (emit_cst) {
      if (!bi_to_i64_word(pool, h->orig_const_bi, tab->limb_scr)) { return 0ULL; }
      wr_u64_le(dst + pos, 0ULL); wr_u64_le(dst + pos + 8ULL, tab->limb_scr[1u]); pos = pos + 16ULL;
    }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (!bi_to_i64_word(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
        return 0ULL;
      }
      wr_u64_le(dst + pos, static_cast<u64>(vmap[rv]));
      wr_u64_le(dst + pos + 8ULL, tab->limb_scr[1u]); pos = pos + 16ULL;
    }
  }
  if (add_homog) {
    wr_u64_le(dst + pos, static_cast<u64>(HYP_LT) | (1ULL << 8ULL));
    wr_u64_le(dst + pos + 8ULL, 0ULL); wr_u64_le(dst + pos + 16ULL, 0xFFFFFFFFFFFFFFFFULL);
    pos = pos + 24ULL;
  }
  u8 *cdst = dst + prob_bytes;
  if (lfk_flags == 0u) {
    wr_u64_le(cdst + 0ULL, static_cast<u64>(n_out_hyps) | (1ULL << 32ULL));
    wr_u64_le(cdst + 8ULL, 0ULL);
    for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
      if (!bi_to_i64_word(pool, w_bi[i], tab->limb_scr)) { return 0ULL; }
      wr_u64_le(cdst + 16ULL + static_cast<u64>(i) * 8ULL, tab->limb_scr[1u]);
    }
  } else {
    wr_u64_le(cdst + 0ULL, static_cast<u64>(n_out_hyps) | (max_limbs << 32ULL));
    wr_u64_le(cdst + 8ULL, 1ULL); u64 cpos = 16ULL;
    for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
      if (w_bi[i] == BI_ZERO) { wr_u64_le(cdst + cpos, 0ULL); cpos = cpos + 8ULL; }
      else {
        u64 dw = bi_unpack_mag(pool, w_bi[i], &tab->limb_scr[16u]);
        wr_u64_le(cdst + cpos, dw); cpos = cpos + 8ULL;
        for (u64 l = 0ULL; l < (dw >> 1ULL); l = l + 1ULL) {
          wr_u64_le(cdst + cpos, tab->limb_scr[16ULL + l]); cpos = cpos + 8ULL;
        }
      }
    }
  }
  out_meta3[0u] = static_cast<u32>(prob_bytes);
  out_meta3[1u] = static_cast<u32>(cert_bytes);
  out_meta3[2u] = lfk_flags;
  return prob_bytes + cert_bytes;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_cpcp_emit "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

u64 farkas_emit_witness_bundle(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  if (bb == nullptr || out_buf == nullptr || out_cap < 32ULL) { return 0ULL; }
  LiraTableau *tab = bb->tab;

  // If B&B tree wasn't populated (direct LRA check), synthesize 1 leaf from tab->conf_*
  if (bb->n_final_nodes == 0u) {
    if (tab->has_conflict == 0u || tab->n_conf == 0u) { return 0ULL; }
    if (allow_ord1 != 0u) {
      u64 olen = farkas_try_emit_ord1(tab, tab->conf_hyps, tab->conf_weights, tab->n_conf,
                                      out_buf + 24ULL, out_cap - 24ULL);
      if (olen > 0ULL) {
        wr_u32_le(out_buf + 0ULL, WIT_KIND_ORD1); wr_u32_le(out_buf + 4ULL, 1u);
        wr_u32_le(out_buf + 8ULL, 1u);            wr_u32_le(out_buf + 12ULL, 0u);
        wr_u32_le(out_buf + 16ULL, static_cast<u32>(olen)); wr_u32_le(out_buf + 20ULL, 0u);
        return 24ULL + olen;
      }
    }
    u32 *meta3 = &tab->col_snap[0u];
    u64 flen = farkas_emit_lfk1(tab, tab->conf_hyps, tab->conf_weights, tab->n_conf,
                                out_buf + 24ULL, out_cap - 24ULL, meta3);
    if (flen == 0ULL) { return 0ULL; }
    wr_u32_le(out_buf + 0ULL, WIT_KIND_LFK1); wr_u32_le(out_buf + 4ULL, 1u);
    wr_u32_le(out_buf + 8ULL, 1u);            wr_u32_le(out_buf + 12ULL, 1u << meta3[2u]);
    wr_u32_le(out_buf + 16ULL, meta3[0u]);    wr_u32_le(out_buf + 20ULL, meta3[1u]);
    return 24ULL + flen;
  }

  if (bb->n_final_nodes == 1u && bb->final_nodes[0u].tag == BB_RAW_LEAF && allow_ord1 != 0u) {
    u32 loff = bb->final_nodes[0u].left_or_off;
    u32 llen = bb->final_nodes[0u].right_or_len;
    u64 olen = farkas_try_emit_ord1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                    out_buf + 24ULL, out_cap - 24ULL);
    if (olen > 0ULL) {
      wr_u32_le(out_buf + 0ULL, WIT_KIND_ORD1); wr_u32_le(out_buf + 4ULL, 1u);
      wr_u32_le(out_buf + 8ULL, 1u);            wr_u32_le(out_buf + 12ULL, 0u);
      wr_u32_le(out_buf + 16ULL, static_cast<u32>(olen)); wr_u32_le(out_buf + 20ULL, 0u);
      return 24ULL + olen;
    }
  }

  u32 n_leaves = 0u; u32 flags_mask = 0u; u64 cur = 16ULL;
  u32 *meta3 = &tab->col_snap[0u];
  for (u32 i = 0u; i < bb->n_final_nodes; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag != BB_RAW_LEAF) { continue; }
    if (cur + 8ULL > out_cap) { return 0ULL; }
    u32 loff = nd->left_or_off; u32 llen = nd->right_or_len;
    u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                out_buf + cur + 8ULL, out_cap - (cur + 8ULL), meta3);
    if (flen == 0ULL) { return 0ULL; }
    wr_u32_le(out_buf + cur, meta3[0u]); wr_u32_le(out_buf + cur + 4ULL, meta3[1u]);
    cur = cur + 8ULL + flen; flags_mask = flags_mask | (1u << meta3[2u]);
    n_leaves = n_leaves + 1u;
  }
  u32 wkind = (bb->n_final_nodes > 1u) ? WIT_KIND_BB_LIA : WIT_KIND_LFK1;
  wr_u32_le(out_buf + 0ULL, wkind);             wr_u32_le(out_buf + 4ULL, n_leaves);
  wr_u32_le(out_buf + 8ULL, bb->n_final_nodes); wr_u32_le(out_buf + 12ULL, flags_mask);
  return cur;
}

static inline u64 farkas_write_lfk_vmap(const LiraTableau *tab, u32 lfk_n_vars,
                                        u8 *vmap_dst, u64 vmap_cap) {
  if (lfk_n_vars == 0u || tab->n_vars > tab->cap_merge) { return 0ULL; }
  u64 need = static_cast<u64>(lfk_n_vars + 1u) * 4ULL;
  if (need > vmap_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < need; z = z + 1ULL) { vmap_dst[z] = 0u; }
  bool all_int = true; u32 mapped = 1u;
  for (u32 rv = 0u; rv < tab->n_vars; rv = rv + 1u) {
    u32 lv = tab->merge_cols2[rv];
    if (lv == LIRA_NONE) { continue; }
    u32 tid = tab->var_dag_tid[rv];
    if (lv == 0u || lv >= lfk_n_vars || tid == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == 0u) { all_int = false; }
    wr_u32_le(vmap_dst + static_cast<u64>(1u + lv) * 4ULL, tid); mapped = mapped + 1u;
  }
  if (mapped != lfk_n_vars) { return 0ULL; }
  wr_u32_le(vmap_dst + 0ULL, all_int ? 0u : 1u); wr_u32_le(vmap_dst + 4ULL, 0u);
  return need;
}

static inline u64 farkas_write_ord_vmap(const LiraTableau *tab, u32 n_ord_vars,
                                        u8 *vmap_dst, u64 vmap_cap) {
  if (n_ord_vars == 0u || n_ord_vars > tab->cap_merge) { return 0ULL; }
  u64 need = static_cast<u64>(n_ord_vars + 2u) * 4ULL;
  if (need > vmap_cap) { return 0ULL; }
  bool all_int = true;
  for (u32 ov = 0u; ov < n_ord_vars; ov = ov + 1u) {
    u32 rv = tab->merge_cols2[ov];
    if (rv >= tab->n_vars || tab->var_dag_tid[rv] == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == 0u) { all_int = false; }
    wr_u32_le(vmap_dst + static_cast<u64>(2u + ov) * 4ULL, tab->var_dag_tid[rv]);
  }
  wr_u32_le(vmap_dst + 0ULL, all_int ? 0u : 1u); wr_u32_le(vmap_dst + 4ULL, 0u);
  return need;
}

u64 farkas_emit_cpcp_cert(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  if (bb == nullptr || out_buf == nullptr || out_cap < 128ULL) { return 0ULL; }
  LiraTableau *tab = bb->tab; BiPool *pool = tab->pool;
  u32 n_fn = bb->n_final_nodes;
  if (n_fn == 0u && tab->has_conflict == 0u) { return 0ULL; }
  u32 n_splits = 0u;
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (bb->final_nodes[i].tag == BB_RAW_SPLIT) { n_splits = n_splits + 1u; }
  }
  const u32 *hids = nullptr; BigRat *ws = nullptr; u32 ne = 0u;
  if (n_splits == 0u) {
    hids = (n_fn == 1u) ? (bb->leaf_hyps + bb->final_nodes[0u].left_or_off) : tab->conf_hyps;
    ws   = (n_fn == 1u) ? (bb->leaf_weights + bb->final_nodes[0u].left_or_off) : tab->conf_weights;
    ne   = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  } else {
    BbRawNode *root = &bb->final_nodes[n_fn - 1u];
    hids = bb->used_hyps + root->used_off; ne = root->used_len;
  }
  if (!lira_tab_ensure_merge(tab, n_fn + ne + 32u)) { return 0ULL; }
  u64 *litx_tmp = reinterpret_cast<u64 *>(tab->merge_rats2);
  u32 *assume_buf = reinterpret_cast<u32 *>(litx_tmp + n_fn + 2u);
  u32 n_lit_x = 0u;
  if (n_splits > 0u) {
    if (n_fn > bb->cap_compact) { return 0ULL; }
    for (u32 i = 0u; i < n_fn; i = i + 1u) {
      BbRawNode *nd = &bb->final_nodes[i];
      if (nd->tag != BB_RAW_SPLIT) { continue; }
      if (nd->split_var >= tab->n_vars || tab->var_dag_tid[nd->split_var] == LIRA_NONE) {
        return 0ULL;
      }
      u64 mag = 0ULL; u32 sgn = 0u;
      if (nd->floor_bi != BI_ZERO) {
        if (bi_limb_len(pool, nd->floor_bi) > 1ULL) { return 0ULL; }
        u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
        sgn = static_cast<u32>(hdr & 1ULL); mag = tab->limb_scr[16u];
        if ((hdr >> 1ULL) > 1ULL || mag > 0x7FFFFFFFFFFFFFFEULL) { return 0ULL; }
      }
      u32 flit = LIRA_NONE;
      if (bb->cpcp_prob_lits != nullptr) {
        for (u32 j = 0u; j < bb->cpcp_n_prob_lits; j = j + 1u) {
          if (bb->cpcp_prob_lits[j] == mag) { flit = j; break; }
        }
      }
      if (flit == LIRA_NONE) {
        if (bb->cpcp_require_prob_lits != 0u) { return 0ULL; }
        for (u32 k = 0u; k < n_lit_x; k = k + 1u) {
          if (litx_tmp[k] == mag) { flit = bb->cpcp_n_prob_lits + k; break; }
        }
        if (flit == LIRA_NONE) {
          litx_tmp[n_lit_x] = mag; flit = bb->cpcp_n_prob_lits + n_lit_x; n_lit_x = n_lit_x + 1u;
        }
      }
      bb->compact_map[i] = flit; bb->compact_stk[i] = sgn;
    }
  }
  bool any_assert = false; u32 n_active = 0u;
  for (u32 k = 0u; k < ne; k = k + 1u) {
    if (n_splits == 0u && br_is_zero(&ws[k])) { continue; }
    u32 hid = hids[k];
    if (hid >= tab->n_hyps) { return 0ULL; }
    n_active = n_active + 1u;
    if (tab->hyp_assert_idx[hid] != LIRA_NONE) { any_assert = true; }
  }
  if (n_active == 0u) { return 0ULL; }
  u32 n_assume = 0u;
  if (any_assert) {
    if (bb->cpcp_concl_tid == LIRA_NONE) { return 0ULL; }
    for (u32 k = 0u; k < ne; k = k + 1u) {
      if (n_splits == 0u && br_is_zero(&ws[k])) { continue; }
      u32 hid = hids[k]; u32 aidx = tab->hyp_assert_idx[hid]; u32 dtid = tab->hyps[hid].dag_tid;
      if (aidx == LIRA_NONE || dtid == LIRA_NONE) { return 0ULL; }
      bool dup = false;
      for (u32 p = 0u; p < n_assume; p = p + 1u) {
        if (assume_buf[2u * p] == aidx && assume_buf[2u * p + 1u] == dtid) { dup = true; break; }
      }
      if (!dup) {
        assume_buf[2u * n_assume] = aidx; assume_buf[2u * n_assume + 1u] = dtid;
        n_assume = n_assume + 1u;
      }
    }
  }
  u32 th_n_arg = (n_splits == 0u) ? 4u : 3u;
  u32 n_steps = n_assume + 1u; u32 step_words = 5u * n_assume + 4u + n_assume + th_n_arg;
  u64 litx_off = 64ULL; u64 step_off = litx_off + static_cast<u64>(n_lit_x) * 8ULL;
  u64 aux_off  = step_off + align8_up(static_cast<u64>(step_words) * 4ULL);
  if (aux_off >= out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_buf[z] = 0u; }
  for (u32 k = 0u; k < n_lit_x; k = k + 1u) {
    wr_u64_le(out_buf + litx_off + static_cast<u64>(k) * 8ULL, litx_tmp[k]);
  }
  u8 *step_bytes = out_buf + step_off;
  for (u32 p = 0u; p < n_assume; p = p + 1u) {
    u64 boff = static_cast<u64>(5u * p) * 4ULL;
    wr_u32_le(step_bytes + boff + 0ULL, STEP_OP_ASSUME);
    wr_u32_le(step_bytes + boff + 4ULL, assume_buf[2u * p + 1u]);
    wr_u32_le(step_bytes + boff + 8ULL, 0u); wr_u32_le(step_bytes + boff + 12ULL, 1u);
    wr_u32_le(step_bytes + boff + 16ULL, assume_buf[2u * p]);
  }
  u64 th_boff = static_cast<u64>(5u * n_assume) * 4ULL; u32 concl_tid = bb->cpcp_concl_tid;
  u64 aux_len = 0ULL; u8 *aux_dst = out_buf + aux_off; u64 aux_cap = out_cap - aux_off;
  u32 *meta3 = &tab->col_snap[0u];
  if (n_splits == 0u) {
    bool used_ord = false;
    if (allow_ord1 != 0u) {
      u64 olen = farkas_try_emit_ord1(tab, hids, ws, ne, aux_dst, aux_cap);
      if (olen > 0ULL) {
        u32 n_ord_vars = rd_u32_le(aux_dst + 4ULL);
        u64 vlen = farkas_write_ord_vmap(tab, n_ord_vars, aux_dst + olen, aux_cap - olen);
        if (vlen > 0ULL) {
          wr_u32_le(step_bytes + th_boff + 0ULL, STEP_OP_SUB_LFK | (1u << 16u));
          wr_u32_le(step_bytes + th_boff + 4ULL, concl_tid);
          wr_u32_le(step_bytes + th_boff + 8ULL, n_assume);
          wr_u32_le(step_bytes + th_boff + 12ULL, 4u);
          for (u32 p = 0u; p < n_assume; p = p + 1u) {
            wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
          }
          u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
          wr_u32_le(step_bytes + ab + 0ULL, 0u);
          wr_u32_le(step_bytes + ab + 4ULL, static_cast<u32>(olen));
          wr_u32_le(step_bytes + ab + 8ULL, 0u); wr_u32_le(step_bytes + ab + 12ULL, 0u);
          aux_len = olen + vlen; used_ord = true;
        }
      }
    }
    if (!used_ord) {
      u64 flen = farkas_emit_lfk1(tab, hids, ws, ne, aux_dst, aux_cap, meta3);
      if (flen == 0ULL) { return 0ULL; }
      u64 vlen = farkas_write_lfk_vmap(tab, rd_u32_le(aux_dst + 4ULL),
                                       aux_dst + flen, aux_cap - flen);
      if (vlen == 0ULL) { return 0ULL; }
      wr_u32_le(step_bytes + th_boff + 0ULL, STEP_OP_SUB_LFK);
      wr_u32_le(step_bytes + th_boff + 4ULL, concl_tid);
      wr_u32_le(step_bytes + th_boff + 8ULL, n_assume); wr_u32_le(step_bytes + th_boff + 12ULL, 4u);
      for (u32 p = 0u; p < n_assume; p = p + 1u) {
        wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
      }
      u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
      wr_u32_le(step_bytes + ab + 0ULL, 0u);        wr_u32_le(step_bytes + ab + 4ULL, meta3[0u]);
      wr_u32_le(step_bytes + ab + 8ULL, meta3[0u]); wr_u32_le(step_bytes + ab + 12ULL, meta3[1u]);
      aux_len = flen + vlen;
    }
  } else {
    u64 cur_aux = align8_up(static_cast<u64>(n_fn) * 24ULL);
    if (cur_aux > aux_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < cur_aux; z = z + 1ULL) { aux_dst[z] = 0u; }
    for (u32 i = 0u; i < n_fn; i = i + 1u) {
      BbRawNode *nd = &bb->final_nodes[i]; u8 *trec = aux_dst + static_cast<u64>(i) * 24ULL;
      if (nd->tag == BB_RAW_LEAF) {
        u32 loff = nd->left_or_off; u32 llen = nd->right_or_len;
        if (cur_aux >= aux_cap) { return 0ULL; }
        u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                    aux_dst + cur_aux, aux_cap - cur_aux, meta3);
        if (flen == 0ULL) { return 0ULL; }
        u64 vlen = farkas_write_lfk_vmap(tab, rd_u32_le(aux_dst + cur_aux + 4ULL),
                                         aux_dst + cur_aux + flen, aux_cap - (cur_aux + flen));
        if (vlen == 0ULL) { return 0ULL; }
        u32 cab = static_cast<u32>(cur_aux);
        wr_u32_le(trec + 0ULL, 0u);         wr_u32_le(trec + 4ULL, cab);
        wr_u32_le(trec + 8ULL, meta3[0u]);  wr_u32_le(trec + 12ULL, cab + meta3[0u]);
        wr_u32_le(trec + 16ULL, meta3[1u]); wr_u32_le(trec + 20ULL, meta3[2u]);
        u64 next_aux = align8_up(cur_aux + flen + vlen);
        if (next_aux > aux_cap) { return 0ULL; }
        for (u64 z = cur_aux + flen + vlen; z < next_aux; z = z + 1ULL) { aux_dst[z] = 0u; }
        cur_aux = next_aux;
      } else {
        wr_u32_le(trec + 0ULL, 1u);                 wr_u32_le(trec + 4ULL,
                                                      tab->var_dag_tid[nd->split_var]);
        wr_u32_le(trec + 8ULL, bb->compact_map[i]); wr_u32_le(trec + 12ULL, bb->compact_stk[i]);
        wr_u32_le(trec + 16ULL, nd->left_or_off);  wr_u32_le(trec + 20ULL, nd->right_or_len);
      }
    }
    wr_u32_le(step_bytes + th_boff + 0ULL, STEP_OP_SUB_LIA);
    wr_u32_le(step_bytes + th_boff + 4ULL, concl_tid);
    wr_u32_le(step_bytes + th_boff + 8ULL, n_assume); wr_u32_le(step_bytes + th_boff + 12ULL, 3u);
    for (u32 p = 0u; p < n_assume; p = p + 1u) {
      wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
    }
    u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
    wr_u32_le(step_bytes + ab + 0ULL, 0u); wr_u32_le(step_bytes + ab + 4ULL, n_fn);
    wr_u32_le(step_bytes + ab + 8ULL, n_fn - 1u); aux_len = cur_aux;
  }
  u64 aux_padded = align8_up(aux_len);
  if (aux_off + aux_padded > out_cap) { return 0ULL; }
  for (u64 p = aux_len; p < aux_padded; p = p + 1ULL) { aux_dst[p] = 0u; }
  wr_u32_le(out_buf + 0ULL, CPCP_MAGIC32);   wr_u32_le(out_buf + 4ULL, CPCP_VERSION32);
  wr_u32_le(out_buf + 24ULL, n_lit_x);       wr_u32_le(out_buf + 28ULL, n_steps);
  wr_u32_le(out_buf + 32ULL, step_words);    wr_u32_le(out_buf + 36ULL, bb->max_bb_depth);
  wr_u32_le(out_buf + 40ULL, 8192u);         wr_u32_le(out_buf + 44ULL, static_cast<u32>(aux_len));
  return aux_off + aux_padded;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_c_api "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

extern \"C\" u64 sundance_lira_ctx_new(u8 *pool_buf, u64 pool_cap,
                                       u32 max_depth, u32 max_nodes, u32 max_pivots) {
  LiraTableau *tab = lira_tab_init(pool_buf, pool_cap, 32u, 32u);
  return (tab == nullptr) ? 0ULL : reinterpret_cast<u64>(
    lira_bb_init(tab, max_depth, max_nodes, max_pivots));
}
extern \"C\" void sundance_lira_enable_cutsat(u64 ctx_h, u32 en) {
  if (ctx_h != 0ULL) { reinterpret_cast<LiraBbState *>(ctx_h)->tab->allow_cutsat = en ? 1u : 0u; }
}
extern \"C\" u64 sundance_lira_get_pool(u64 ctx_h) {
  return (ctx_h == 0ULL) ? 0ULL : reinterpret_cast<u64>(
    reinterpret_cast<LiraBbState *>(ctx_h)->tab->pool);
}
extern \"C\" u32 sundance_lira_ensure_pool(u64 ctx_h, u64 min_free) {
  if (ctx_h == 0ULL) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (!lira_ensure_bipool(tab, min_free)) { tab->oom_flag = 1u; return 0u; }
  return 1u;
}
static inline bool bi_handle_valid(BiPool *pool, u64 h) {
  if (h == BI_OOM) { return false; }
  if ((h & 1ULL) != 0ULL) { return true; }
  u64 idx = (h >> 1ULL) - 1ULL;
  if (idx >= pool->len) { return false; }
  const u64 *limbs = reinterpret_cast<const u64 *>(pool->limbs);
  u64 n = limbs[idx] >> 1ULL;
  return (n > 0ULL && n < pool->len - idx && limbs[idx + n] != 0ULL);
}
extern \"C\" u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared) {
  return lira_tab_add_var(reinterpret_cast<LiraBbState *>(ctx_h)->tab,
                          static_cast<u8>(is_int), dag_tid, static_cast<u8>(is_shared));
}
extern \"C\" void sundance_lira_mark_var_vmap(u64 ctx_h, u32 var_id) {
  if (ctx_h == 0ULL) { return; }
  LiraTableau *t = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (var_id < t->n_vars && t->var_dag_tid[var_id] != LIRA_NONE) { t->var_is_shared[var_id] = 2u; }
}
extern \"C\" u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 kind, i64 c0,
                                           const u32 *vars, const i64 *coeffs, u32 nt) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab; BiPool *pool = tab->pool;
  u64 c0_bi = bi_from_i64(pool, c0);
  if (c0_bi == BI_OOM) { tab->oom_flag = 1u; return LIRA_NONE; }
  if (nt > 512u) { return LIRA_NONE; }
  u64 *cbuf = &tab->limb_scr[256u];
  for (u32 i = 0u; i < nt; i = i + 1u) {
    cbuf[i] = bi_from_i64(pool, coeffs[i]);
    if (cbuf[i] == BI_OOM) { tab->oom_flag = 1u; return LIRA_NONE; }
  }
  u32 hid = lira_register_hyp(tab, kind, c0_bi, vars, cbuf, nt, 0, LIRA_NONE, HYP_FLAG_ORIG);
  return (hid != LIRA_NONE && tab->n_elim > 0u && !lira_apply_active_eq_elims(tab, hid))
           ? LIRA_NONE : hid;
}
extern \"C\" u32 sundance_lira_add_hyp_bignum(u64 ctx_h, u32 kind, u64 c0_bi,
                                              const u32 *vars, const u64 *coeffs_bi, u32 nt) {
  if (ctx_h == 0ULL || kind > HYP_EQ || (nt > 0u && (vars == nullptr || coeffs_bi == nullptr))) {
    return LIRA_NONE;
  }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (!lira_ensure_bipool(tab, static_cast<u64>(nt) * 8ULL + 256ULL)) {
    tab->oom_flag = 1u; return LIRA_NONE;
  }
  BiPool *pool = tab->pool;
  if (!bi_handle_valid(pool, c0_bi)) { return LIRA_NONE; }
  for (u32 i = 0u; i < nt; i = i + 1u) {
    if (vars[i] >= tab->n_vars || !bi_handle_valid(pool, coeffs_bi[i])) { return LIRA_NONE; }
  }
  u32 hid = lira_register_hyp(tab, kind, c0_bi, vars, coeffs_bi, nt, 0, LIRA_NONE, HYP_FLAG_ORIG);
  return (hid != LIRA_NONE && tab->n_elim > 0u && !lira_apply_active_eq_elims(tab, hid))
           ? LIRA_NONE : hid;
}
extern \"C\" void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (hyp_id < tab->n_hyps) { tab->hyps[hyp_id].lit = lit; tab->hyps[hyp_id].dag_tid = dag_tid; }
}
extern \"C\" void sundance_lira_set_hyp_assert(u64 ctx_h, u32 hyp_id, u32 assert_idx, u32 dag_tid) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (hyp_id < tab->n_hyps) {
    tab->hyp_assert_idx[hyp_id] = assert_idx; tab->hyps[hyp_id].dag_tid = dag_tid;
  }
}
extern \"C\" void sundance_lira_set_cpcp_prob(u64 ctx_h, u32 concl_tid, const u64 *prob_lits,
                                              u32 n_prob_lits, u32 require_prob_lits) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  bb->cpcp_concl_tid = concl_tid; bb->cpcp_prob_lits = prob_lits;
  bb->cpcp_n_prob_lits = n_prob_lits; bb->cpcp_require_prob_lits = require_prob_lits;
}
extern \"C\" u32 sundance_lira_get_bb_split_mags(u64 ctx_h, u64 *out_mags, u32 max_mags) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab; BiPool *pool = tab->pool; u32 cnt = 0u;
  for (u32 i = 0u; i < bb->n_final_nodes; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag != BB_RAW_SPLIT) { continue; }
    u64 mag = 0ULL;
    if (nd->floor_bi != BI_ZERO) {
      if (bi_limb_len(pool, nd->floor_bi) > 1ULL) { return LIRA_NONE; }
      u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
      mag = tab->limb_scr[16u];
      if ((hdr >> 1ULL) > 1ULL || mag > 0x7FFFFFFFFFFFFFFEULL) { return LIRA_NONE; }
    }
    bool dup = false;
    for (u32 j = 0u; j < cnt; j = j + 1u) {
      if (out_mags != nullptr && j < max_mags && out_mags[j] == mag) { dup = true; break; }
    }
    if (!dup) {
      if (out_mags != nullptr && cnt < max_mags) { out_mags[cnt] = mag; }
      cnt = cnt + 1u;
    }
  }
  return cnt;
}
extern \"C\" u32 sundance_lira_eq_elim(u64 ctx_h, u32 eq_hyp_id) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (tab->idl_mode != 0u && !lra_idl_fallback_to_tableau(tab)) { return 0u; }
  if (!lira_eq_elim_step(tab, eq_hyp_id)) { return 0u; }
  u32 ridx = tab->n_elim - 1u;
  for (u32 h = 0u; h < tab->n_hyps; h = h + 1u) {
    if (h != eq_hyp_id && !lira_eq_elim_subst_hyp(tab, ridx, h)) { return 0u; }
  }
  return 1u;
}
extern \"C\" u32 sundance_lira_push(u64 ctx_h) {
  return lra_push_level(reinterpret_cast<LiraBbState *>(ctx_h)->tab) ? 1u : 0u;
}
extern \"C\" void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl) {
  lra_backtrack(reinterpret_cast<LiraBbState *>(ctx_h)->tab, target_lvl);
}
extern \"C\" u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id) {
  return lra_assert_hyp(reinterpret_cast<LiraBbState *>(ctx_h)->tab, hyp_id) ? 1u : 0u;
}
extern \"C\" u64 sundance_lira_check_lra(u64 ctx_h) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  bb->n_final_nodes = 0u; return lra_simplex_check(bb->tab, bb->max_pivots);
}
extern \"C\" u64 sundance_lira_check_lira(u64 ctx_h) {
  return lira_bb_solve(reinterpret_cast<LiraBbState *>(ctx_h));
}

extern \"C\" u32 sundance_lira_get_model_i64(u64 ctx_h, u32 var_id, i64 *out_nd2) {
  if (ctx_h == 0ULL || out_nd2 == nullptr) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (var_id >= tab->n_vars) { return 0u; }
  if (!bi_to_i64_word(tab->pool, tab->model_val[var_id].num, tab->limb_scr)) { return 0u; }
  i64 num = static_cast<i64>(tab->limb_scr[1u]);
  if (!bi_to_i64_word(tab->pool, tab->model_val[var_id].den, tab->limb_scr)) { return 0u; }
  i64 den = static_cast<i64>(tab->limb_scr[1u]);
  out_nd2[0u] = num; out_nd2[1u] = den;
  return 1u;
}
extern \"C\" u32 sundance_lira_get_model_bignum(u64 ctx_h, u32 var_id, u64 *out_nd2) {
  if (ctx_h == 0ULL || out_nd2 == nullptr) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (var_id >= tab->n_vars) { return 0u; }
  out_nd2[0u] = tab->model_val[var_id].num; out_nd2[1u] = tab->model_val[var_id].den;
  return 1u;
}
extern \"C\" u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits) {
  return lira_bb_extract_conflict_lits(reinterpret_cast<const LiraBbState *>(ctx_h),
                                       out_lits, max_lits);
}
extern \"C\" u32 sundance_lira_no_discover(u64 ctx_h, u32 *out_pairs_uv, u32 max_pairs) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  u32 n = lira_no_discover_model_equalities(bb);
  u32 copy_n = (n < max_pairs) ? n : max_pairs;
  for (u32 i = 0u; i < copy_n; i = i + 1u) {
    out_pairs_uv[2u * i] = bb->model_eqs[i].u_var;
    out_pairs_uv[2u * i + 1u] = bb->model_eqs[i].v_var;
  }
  return n;
}
extern \"C\" u32 sundance_lira_no_implied_eq(u64 ctx_h, u32 u_var, u32 v_var) {
  return lira_no_is_implied_equality(reinterpret_cast<LiraBbState *>(ctx_h), u_var, v_var)
             ? 1u : 0u;
}
extern \"C\" u32 sundance_lira_no_trichotomy(u64 ctx_h, u32 u_var, u32 v_var, u32 *out_hyps3) {
  return lira_no_request_trichotomy(reinterpret_cast<LiraBbState *>(ctx_h), u_var, v_var, out_hyps3)
             ? 1u : 0u;
}
extern \"C\" u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  return farkas_emit_witness_bundle(reinterpret_cast<LiraBbState *>(ctx_h),
                                    out_buf, out_cap, allow_ord1);
}
extern \"C\" u64 sundance_lira_emit_cpcp_cert(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  return farkas_emit_cpcp_cert(reinterpret_cast<LiraBbState *>(ctx_h),
                               out_buf, out_cap, allow_ord1);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_lia1_base "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

static inline void lia1_put_u64(Lia1Out *o, u64 v) {
  if (o->err != 0u || o->pos + 8ULL > o->cap) { o->err = 1u; return; }
  wr_u64_le(o->dst + o->pos, v);
  o->pos = o->pos + 8ULL;
}

void lia1_put_int(Lia1Out *o, BiPool *pool, u64 bi, u64 *scr) {
  if (o->err != 0u) { return; }
  if (o->mode == 0u) {
    if (!bi_to_i64_word(pool, bi, scr)) { o->err = 1u; return; }
    lia1_put_u64(o, scr[1u]);
    return;
  }
  if (bi == BI_ZERO) { lia1_put_u64(o, 0ULL); return; }
  u64 nl = bi_limb_len(pool, bi);
  if (nl == 0ULL || nl > 64ULL) { o->err = 1u; return; }
  u64 dw = bi_unpack_mag(pool, bi, scr);
  if ((dw >> 1ULL) != nl) { o->err = 1u; return; }
  lia1_put_u64(o, dw);
  for (u64 l = 0ULL; l < nl; l = l + 1ULL) { lia1_put_u64(o, scr[l]); }
}

u32 lia1_clear_weights(BiPool *pool, const BigRat *ws, const u32 *hids,
                       u32 ne, u32 *out_hids, u64 *out_wbi) {
  u64 lcm_d = BI_ONE;
  u32 m = 0u;
  for (u32 i = 0u; i < ne; i = i + 1u) {
    if (br_is_zero(&ws[i])) { continue; }
    out_hids[m] = hids[i];
    u64 g0 = bi_gcd(pool, lcm_d, ws[i].den);
    if (g0 == BI_OOM) { return 0u; }
    u64 dq = bi_divmod(pool, ws[i].den, g0, nullptr);
    if (dq == BI_OOM) { return 0u; }
    lcm_d = bi_mul(pool, lcm_d, dq);
    if (lcm_d == BI_OOM) { return 0u; }
    m = m + 1u;
  }
  if (m == 0u) { return 0u; }
  u64 g_all = BI_ZERO;
  u32 wp = 0u;
  for (u32 i = 0u; i < ne; i = i + 1u) {
    if (br_is_zero(&ws[i])) { continue; }
    u64 sc = bi_divmod(pool, lcm_d, ws[i].den, nullptr);
    if (sc == BI_OOM) { return 0u; }
    u64 wb = bi_mul(pool, ws[i].num, sc);
    if (wb == BI_OOM) { return 0u; }
    out_wbi[wp] = wb;
    g_all = bi_gcd(pool, g_all, wb);
    if (g_all == BI_OOM) { return 0u; }
    wp = wp + 1u;
  }
  if (g_all != BI_ZERO && g_all != BI_ONE) {
    for (u32 p = 0u; p < m; p = p + 1u) {
      out_wbi[p] = bi_divmod(pool, out_wbi[p], g_all, nullptr);
      if (out_wbi[p] == BI_OOM) { return 0u; }
    }
  }
  return m;
}

u64 lia1_finish_step_aux(const LiraTableau *tab, u64 lp_and_lc,
                         u8 *aux_dst, u64 aux_cap, const LiraStepEmitReq *req, u32 *out_step6) {
  u64 lp_len = lp_and_lc & 0xFFFFFFFFULL;
  u64 lc_len = lp_and_lc >> 32ULL;
  u32 n_lia_vars = rd_u32_le(aux_dst + 4ULL);
  if (n_lia_vars == 0u || n_lia_vars > tab->cap_merge || req->arith_sort == 1u) { return 0ULL; }
  u64 vlen = static_cast<u64>(n_lia_vars + 2u) * 4ULL;
  u64 end_ab = lp_len + lc_len; u64 tot = align8_up(end_ab + vlen);
  if (end_ab > aux_cap || tot > aux_cap) { return 0ULL; }
  u8 *vd = aux_dst + end_ab;
  wr_u32_le(vd + 0ULL, 0u); wr_u32_le(vd + 4ULL, 0u);
  for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) {
    u32 rv = tab->merge_cols2[cv];
    if (rv >= tab->n_vars || tab->var_is_int[rv] == static_cast<u8>(0u)) { return 0ULL; }
    u32 tid = (req->var_tid_map != nullptr) ? req->var_tid_map[rv] : tab->var_dag_tid[rv];
    if (tid == LIRA_NONE) { return 0ULL; }
    wr_u32_le(vd + static_cast<u64>(2u + cv) * 4ULL, tid);
  }
  for (u64 z = end_ab + vlen; z < tot; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }
  u32 abase = req->aux_base_off;
  out_step6[0u] = STEP_OP_SUB_LIA | (1u << 16u); out_step6[1u] = 4u;
  out_step6[2u] = abase; out_step6[3u] = static_cast<u32>(lp_len);
  out_step6[4u] = abase + static_cast<u32>(lp_len); out_step6[5u] = static_cast<u32>(lc_len);
  return tot;
}

u64 lia1_emit_prob(LiraTableau *tab, const u32 *act_hyps, u32 m,
                   const LiraStepEmitReq *req, u8 *dst, u64 dst_cap) {
  if (m == 0u || m > 65536u || req->arith_sort == 1u || tab->n_vars > tab->cap_merge) {
    return 0ULL;
  }
  BiPool *pool = tab->pool;
  u32 *c_to_raw = tab->merge_cols2;
  u32 *raw_to_c = reinterpret_cast<u32 *>(tab->merge_rats2);
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) { raw_to_c[v] = LIRA_NONE; }
  u32 n_lia_vars = 0u;
  u64 tot_terms = 0ULL;
  for (u32 i = 0u; i < m; i = i + 1u) {
    u32 hid = act_hyps[i];
    if (hid >= tab->n_hyps) { return 0ULL; }
    const LiraHyp *h = &tab->hyps[hid];
    if (h->flags != HYP_FLAG_ORIG || h->kind > HYP_EQ) { return 0ULL; }
    u64 c_bi = (h->kind == HYP_LT) ? bi_add(pool, h->orig_const_bi, BI_ONE) : h->orig_const_bi;
    if (c_bi == BI_OOM || !lia1_check_i52(pool, c_bi, tab->limb_scr)) { return 0ULL; }
    tot_terms = tot_terms + static_cast<u64>(h->orig_n_terms);
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (rv >= tab->n_vars || tab->var_is_int[rv] == static_cast<u8>(0u)) { return 0ULL; }
      u32 tid = (req->var_tid_map != nullptr) ? req->var_tid_map[rv] : tab->var_dag_tid[rv];
      if (tid == LIRA_NONE ||
          !lia1_check_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
        return 0ULL;
      }
      if (raw_to_c[rv] == LIRA_NONE) {
        raw_to_c[rv] = n_lia_vars; c_to_raw[n_lia_vars] = rv; n_lia_vars = n_lia_vars + 1u;
      }
    }
  }
  for (u32 rv = 0u; rv < tab->n_vars && n_lia_vars < 4096u; rv = rv + 1u) {
    if (tab->var_is_shared[rv] == static_cast<u8>(2u) &&
        tab->var_is_int[rv] != static_cast<u8>(0u) && raw_to_c[rv] == LIRA_NONE) {
      u32 tid = (req->var_tid_map != nullptr) ? req->var_tid_map[rv] : tab->var_dag_tid[rv];
      if (tid != LIRA_NONE) {
        raw_to_c[rv] = n_lia_vars; c_to_raw[n_lia_vars] = rv; n_lia_vars = n_lia_vars + 1u;
      }
    }
  }
  if (n_lia_vars == 0u || n_lia_vars > 65536u) { return 0ULL; }
  u64 prob_bytes = (2ULL + 3ULL * static_cast<u64>(m) + 2ULL * tot_terms) * 8ULL;
  if (prob_bytes > dst_cap) { return 0ULL; }
  wr_u64_le(dst + 0ULL, LIA1_PROB_MAGIC64 | (static_cast<u64>(n_lia_vars) << 32ULL));
  wr_u64_le(dst + 8ULL, static_cast<u64>(m));
  u64 pos = 16ULL;
  for (u32 i = 0u; i < m; i = i + 1u) {
    const LiraHyp *h = &tab->hyps[act_hyps[i]];
    u64 c_bi = (h->kind == HYP_LT) ? bi_add(pool, h->orig_const_bi, BI_ONE) : h->orig_const_bi;
    if (c_bi == BI_OOM || !lia1_check_i52(pool, c_bi, tab->limb_scr)) { return 0ULL; }
    wr_u64_le(dst + pos + 0ULL,
              ((h->kind == HYP_EQ) ? 1ULL : 0ULL) | (static_cast<u64>(h->orig_n_terms) << 8ULL));
    wr_u64_le(dst + pos + 8ULL,  tab->limb_scr[1u]);
    wr_u64_le(dst + pos + 16ULL, 0ULL);
    pos = pos + 24ULL;
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (!lia1_check_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
        return 0ULL;
      }
      wr_u64_le(dst + pos + 0ULL, static_cast<u64>(raw_to_c[rv]));
      wr_u64_le(dst + pos + 8ULL, tab->limb_scr[1u]);
      pos = pos + 16ULL;
    }
  }
  return prob_bytes;
}

void lia1_emit_farkas_op(Lia1Out *o, BiPool *pool, u64 out_kind,
                         const u32 *fids, const u64 *w_bi, u32 k) {
  u64 *scr = reinterpret_cast<u64 *>(o + 1);
  lia1_put_u64(o, LIA_OP_FARKAS); lia1_put_u64(o, out_kind); lia1_put_u64(o, static_cast<u64>(k));
  for (u32 p = 0u; p < k; p = p + 1u) {
    lia1_put_u64(o, static_cast<u64>(fids[p])); lia1_put_int(o, pool, w_bi[p], scr);
  }
}

u64 lia1_hyp_coeff_gcd(const LiraTableau *tab, u32 hid) {
  const LiraHyp *h = &tab->hyps[hid];
  u64 g = BI_ZERO;
  for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
    g = bi_gcd(tab->pool, g, tab->hyp_coeffs[h->orig_term_off + t]);
    if (g == BI_OOM) { return BI_OOM; }
  }
  return (g == BI_ZERO) ? BI_ONE : g;
}

void lia1_emit_ceildiv2_ops(Lia1Out *o, const LiraTableau *tab,
                            u64 h01, u64 f01, u64 base_id) {
  BiPool *pool = tab->pool; u64 *scr = reinterpret_cast<u64 *>(o + 1);
  u64 d0 = lia1_hyp_coeff_gcd(tab, static_cast<u32>(h01 & 0xFFFFFFFFULL));
  u64 d1 = lia1_hyp_coeff_gcd(tab, static_cast<u32>(h01 >> 32ULL));
  if (d0 == BI_OOM || d1 == BI_OOM) { o->err = 1u; return; }
  lia1_put_u64(o, LIA_OP_CEIL_DIV); lia1_put_u64(o, f01 & 0xFFFFFFFFULL);
  lia1_put_int(o, pool, d0, scr);
  lia1_put_u64(o, LIA_OP_CEIL_DIV); lia1_put_u64(o, f01 >> 32ULL);
  lia1_put_int(o, pool, d1, scr);
  lia1_put_u64(o, LIA_OP_FARKAS);   lia1_put_u64(o, 0ULL); lia1_put_u64(o, 2ULL);
  lia1_put_u64(o, base_id);         lia1_put_int(o, pool, BI_ONE, scr);
  lia1_put_u64(o, base_id + 1ULL);  lia1_put_int(o, pool, BI_ONE, scr);
  lia1_put_u64(o, LIA_OP_UNSAT);    lia1_put_u64(o, base_id + 2ULL);
}

void lia1_emit_dvd1_op(Lia1Out *o, BiPool *pool, u64 g_div, u64 eq_id) {
  u64 *scr = reinterpret_cast<u64 *>(o + 1);
  lia1_put_u64(o, LIA_OP_DVD_COMB); lia1_put_int(o, pool, g_div, scr);
  lia1_put_u64(o, 1ULL); lia1_put_u64(o, 1ULL); lia1_put_u64(o, eq_id);
  lia1_put_int(o, pool, BI_ONE, scr); lia1_put_int(o, pool, BI_ZERO, scr);
}

u64 farkas_emit_lia1_gcd(LiraBbState *bb, u8 *aux_dst, u64 aux_cap,
                         const LiraStepEmitReq *req, u32 *out_step6) {
  LiraTableau *tab = bb->tab; u32 n_fn = bb->n_final_nodes;
  const u32 *hids = (n_fn == 1u) ? (bb->leaf_hyps + bb->final_nodes[0u].left_or_off)
                                 : tab->conf_hyps;
  BigRat *ws = (n_fn == 1u) ? (bb->leaf_weights + bb->final_nodes[0u].left_or_off)
                            : tab->conf_weights;
  u32 ne = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  u64 need_m = static_cast<u64>(tab->n_vars) + 2ULL * static_cast<u64>(ne) + 32ULL;
  if (ne == 0u || req->arith_sort == 1u || need_m > 0x0FFFFFFFULL ||
      !lira_ensure_bipool(tab, 4096ULL) || !lira_tab_ensure_merge(tab, static_cast<u32>(need_m))) {
    return 0ULL;
  }
  BiPool *pool = tab->pool; u32 *act_hyps = tab->merge_cols;
  u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 m = lia1_clear_weights(pool, ws, hids, ne, act_hyps, w_bi);
  if (m == 0u) { return 0ULL; }
  u64 leaf_tag = (n_fn == 1u) ? bb->final_nodes[0u].floor_bi : tab->gcd_div_bi;
  if (leaf_tag == BI_ONE) {
    if (m != 2u || act_hyps[0u] >= tab->n_hyps || act_hyps[1u] >= tab->n_hyps ||
        tab->hyps[act_hyps[0u]].kind >= HYP_EQ || tab->hyps[act_hyps[1u]].kind >= HYP_EQ) {
      return 0ULL;
    }
    u64 lp_len = lia1_emit_prob(tab, act_hyps, 2u, req, aux_dst, aux_cap);
    if (lp_len == 0ULL) { return 0ULL; }
    Lia1Out *o = reinterpret_cast<Lia1Out *>(&tab->limb_scr[64u]);
    o->dst = aux_dst + lp_len; o->cap = aux_cap - lp_len; o->pos = 0ULL;
    o->mode = 0u; o->err = 0u;
    lia1_put_u64(o, LIA1_CERT_MAGIC64); lia1_put_u64(o, 0ULL);
    lia1_put_u64(o, 5ULL);              lia1_put_u64(o, 1ULL);
    u64 h01 = static_cast<u64>(act_hyps[0u]) | (static_cast<u64>(act_hyps[1u]) << 32ULL);
    lia1_emit_ceildiv2_ops(o, tab, h01, 1ULL << 32ULL, 2ULL);
    if (o->err != 0u || lp_len >= 0x100000000ULL || o->pos >= 0x100000000ULL) { return 0ULL; }
    return lia1_finish_step_aux(tab, lp_len | (o->pos << 32ULL), aux_dst, aux_cap, req, out_step6);
  }
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act_hyps[i] >= tab->n_hyps || tab->hyps[act_hyps[i]].kind != HYP_EQ) { return 0ULL; }
  }
  u64 lp_len = lia1_emit_prob(tab, act_hyps, m, req, aux_dst, aux_cap);
  if (lp_len == 0ULL) { return 0ULL; }
  u32 n_lia_vars = rd_u32_le(aux_dst + 4ULL);
  u32 *raw_to_c = reinterpret_cast<u32 *>(tab->merge_rats2);
  u64 *acc_cv = w_bi + m;
  for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) { acc_cv[cv] = BI_ZERO; }
  u64 c_sum = BI_ZERO;
  for (u32 i = 0u; i < m; i = i + 1u) {
    const LiraHyp *h = &tab->hyps[act_hyps[i]];
    u64 pc = bi_mul(pool, w_bi[i], h->orig_const_bi);
    if (pc == BI_OOM) { return 0ULL; }
    c_sum = bi_add(pool, c_sum, pc);
    if (c_sum == BI_OOM) { return 0ULL; }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 cv = raw_to_c[tab->hyp_vars[h->orig_term_off + t]];
      u64 pt = bi_mul(pool, w_bi[i], tab->hyp_coeffs[h->orig_term_off + t]);
      if (pt == BI_OOM) { return 0ULL; }
      acc_cv[cv] = bi_add(pool, acc_cv[cv], pt);
      if (acc_cv[cv] == BI_OOM) { return 0ULL; }
    }
  }
  u64 g = BI_ZERO;
  for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) {
    if (acc_cv[cv] != BI_ZERO) {
      g = bi_gcd(pool, g, acc_cv[cv]);
      if (g == BI_OOM) { return 0ULL; }
    }
  }
  tab->limb_scr[8u] = BI_ZERO;
  if (g == BI_ZERO || g == BI_ONE ||
      bi_divmod(pool, c_sum, g, &tab->limb_scr[8u]) == BI_OOM || tab->limb_scr[8u] == BI_ZERO) {
    return 0ULL;
  }
  bool skip_fk = (m == 1u && w_bi[0u] == BI_ONE);
  u64 eq_id = skip_fk ? 0ULL : static_cast<u64>(m);
  u64 dvd_id = skip_fk ? static_cast<u64>(m) : static_cast<u64>(m + 1u);
  u64 max_facts = dvd_id + 1ULL;
  bool mode0 = (n_lia_vars <= 65536u && max_facts <= 65536ULL);
  u64 peak_l = bi_limb_len(pool, g);
  if (bi_limb_len(pool, c_sum) > peak_l) { peak_l = bi_limb_len(pool, c_sum); }
  if (!bi_to_i64_word(pool, g, tab->limb_scr) || !bi_to_i64_word(pool, c_sum, tab->limb_scr)) {
    mode0 = false;
  }
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (bi_limb_len(pool, w_bi[i]) > peak_l) { peak_l = bi_limb_len(pool, w_bi[i]); }
    if (!bi_to_i64_word(pool, w_bi[i], tab->limb_scr) || tab->limb_scr[0u] > (1ULL << 46ULL)) {
      mode0 = false;
    }
    act_hyps[i] = i;
  }
  for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) {
    if (bi_limb_len(pool, acc_cv[cv]) > peak_l) { peak_l = bi_limb_len(pool, acc_cv[cv]); }
    if (!bi_to_i64_word(pool, acc_cv[cv], tab->limb_scr)) { mode0 = false; }
  }
  u64 max_l = (peak_l < 1ULL ? 1ULL : peak_l) + 2ULL;
  if (!mode0 && (max_l > 64ULL || n_lia_vars > 4096u || max_facts > 4096ULL)) { return 0ULL; }

  Lia1Out *o = reinterpret_cast<Lia1Out *>(&tab->limb_scr[64u]);
  o->dst = aux_dst + lp_len; o->cap = aux_cap - lp_len; o->pos = 0ULL;
  o->mode = mode0 ? 0u : 1u; o->err = 0u;
  lia1_put_u64(o, LIA1_CERT_MAGIC64); lia1_put_u64(o, mode0 ? 0ULL : 1ULL);
  lia1_put_u64(o, max_facts); lia1_put_u64(o, mode0 ? 1ULL : (max_l | (1ULL << 32ULL)));
  if (!skip_fk) { lia1_emit_farkas_op(o, pool, 1ULL, act_hyps, w_bi, m); }
  lia1_emit_dvd1_op(o, pool, g, eq_id);
  lia1_put_u64(o, LIA_OP_UNSAT); lia1_put_u64(o, dvd_id);
  if (o->err != 0u || lp_len >= 0x100000000ULL || o->pos >= 0x100000000ULL) { return 0ULL; }
  return lia1_finish_step_aux(tab, lp_len | (o->pos << 32ULL), aux_dst, aux_cap, req, out_step6);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_lia1_bb "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

struct Lia1BbEmitWs {
  Lia1Out out; u64 scr[72];
  u32 dfs_node[260], dfs_phase[260], dfs_saved_n[260];
  u32 path_var[260], path_dir[260], path_fact[260];
  u64 path_const[260], max_limbs;
  u32 m_orig, root_uoff, depth, cur_n_facts, peak_facts, cur_bsp, peak_bsp;
};

static inline void lia1_bb_put_u64(Lia1Out *o, u64 v) {
  if (o->err != 0u || o->pos + 8ULL > o->cap) { o->err = 1u; return; }
  wr_u64_le(o->dst + o->pos, v);
  o->pos = o->pos + 8ULL;
}

static void lia1_bb_put_branch(Lia1Out *o, BiPool *pool, u32 cv, u64 neg_fl) {
  u64 *scr = reinterpret_cast<u64 *>(o + 1);
  if (o->mode == 0u && (!bi_to_i64_word(pool, neg_fl, scr) || scr[1u] == 0x8000000000000001ULL)) {
    o->err = 1u; return;
  }
  lia1_bb_put_u64(o, LIA_OP_BRANCH);
  lia1_put_int(o, pool, neg_fl, scr);
  lia1_bb_put_u64(o, 1ULL);
  lia1_bb_put_u64(o, static_cast<u64>(cv));
  lia1_put_int(o, pool, BI_ONE, scr);
}

static bool lia1_prescan_bb(LiraBbState *bb, u32 n_lia_vars, Lia1BbEmitWs *ws) {
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  bool mode0 = (n_lia_vars <= 65536u && ws->m_orig <= 65536u);
  u64 peak_l = 1ULL;
  u32 *act_hids = tab->merge_cols;
  u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  for (u32 i = 0u; i < bb->n_final_nodes; i = i + 1u) {
    const BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag == BB_RAW_SPLIT) {
      u64 neg_fl = bi_neg(pool, nd->floor_bi);
      u64 ceil_b = bi_add(pool, nd->floor_bi, BI_ONE);
      if (neg_fl == BI_OOM || ceil_b == BI_OOM) { return false; }
      if (bi_limb_len(pool, neg_fl) > peak_l) { peak_l = bi_limb_len(pool, neg_fl); }
      if (bi_limb_len(pool, ceil_b) > peak_l) { peak_l = bi_limb_len(pool, ceil_b); }
      if (!bi_to_i64_word(pool, neg_fl, tab->limb_scr) ||
          tab->limb_scr[0u] >= 0x10000000000000ULL ||
          !bi_to_i64_word(pool, ceil_b, tab->limb_scr) ||
          tab->limb_scr[0u] >= 0x10000000000000ULL) {
        mode0 = false;
      }
      continue;
    }
    u32 loff = nd->left_or_off;
    u32 k = lia1_clear_weights(pool, bb->leaf_weights + loff, bb->leaf_hyps + loff,
                               nd->right_or_len, act_hids, w_bi);
    if (k == 0u) { return false; }
    if (nd->floor_bi == BI_ONE) {
      if (k != 2u || tab->hyps[act_hids[0u]].kind >= HYP_EQ ||
          tab->hyps[act_hids[1u]].kind >= HYP_EQ ||
          tab->hyps[act_hids[0u]].flags != HYP_FLAG_ORIG ||
          tab->hyps[act_hids[1u]].flags != HYP_FLAG_ORIG) {
        return false;
      }
      continue;
    }
    u64 c_sum = BI_ZERO;
    for (u32 p = 0u; p < k; p = p + 1u) {
      const LiraHyp *h = &tab->hyps[act_hids[p]];
      if (nd->floor_bi == BI_ZERO && h->kind != HYP_EQ && bi_is_neg(pool, w_bi[p]) != 0ULL) {
        return false;
      }
      if (nd->floor_bi != BI_ZERO && h->kind != HYP_EQ) { return false; }
      if (bi_limb_len(pool, w_bi[p]) > peak_l) { peak_l = bi_limb_len(pool, w_bi[p]); }
      if (!bi_to_i64_word(pool, w_bi[p], tab->limb_scr) || tab->limb_scr[0u] > (1ULL << 46ULL)) {
        mode0 = false;
      }
      u64 c_bi = (h->kind == HYP_LT) ? bi_add(pool, h->orig_const_bi, BI_ONE) : h->orig_const_bi;
      if (c_bi == BI_OOM) { return false; }
      u64 pc = bi_mul(pool, w_bi[p], c_bi);
      if (pc == BI_OOM) { return false; }
      c_sum = bi_add(pool, c_sum, pc);
      if (c_sum == BI_OOM) { return false; }
    }
    if (bi_limb_len(pool, c_sum) > peak_l) { peak_l = bi_limb_len(pool, c_sum); }
    if (!bi_to_i64_word(pool, c_sum, tab->limb_scr)) { mode0 = false; }
    if (nd->floor_bi == BI_ZERO) {
      if (c_sum == BI_ZERO || bi_is_neg(pool, c_sum) != 0ULL) { return false; }
    } else {
      if (bi_limb_len(pool, nd->floor_bi) > peak_l) { peak_l = bi_limb_len(pool, nd->floor_bi); }
      if (!bi_to_i64_word(pool, nd->floor_bi, tab->limb_scr)) { mode0 = false; }
      u32 *raw_to_c = reinterpret_cast<u32 *>(tab->merge_rats2);
      u64 *acc_cv = w_bi + k;
      for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) { acc_cv[cv] = BI_ZERO; }
      for (u32 p = 0u; p < k; p = p + 1u) {
        const LiraHyp *h = &tab->hyps[act_hids[p]];
        for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
          u32 cv = raw_to_c[tab->hyp_vars[h->orig_term_off + t]];
          u64 pt = bi_mul(pool, w_bi[p], tab->hyp_coeffs[h->orig_term_off + t]);
          if (pt == BI_OOM) { return false; }
          acc_cv[cv] = bi_add(pool, acc_cv[cv], pt);
          if (acc_cv[cv] == BI_OOM) { return false; }
        }
      }
      for (u32 cv = 0u; cv < n_lia_vars; cv = cv + 1u) {
        if (bi_limb_len(pool, acc_cv[cv]) > peak_l) { peak_l = bi_limb_len(pool, acc_cv[cv]); }
        if (!bi_to_i64_word(pool, acc_cv[cv], tab->limb_scr)) { mode0 = false; }
      }
    }
  }
  ws->out.mode = mode0 ? 0u : 1u;
  ws->max_limbs = peak_l + 2ULL;
  return mode0 || (ws->max_limbs <= 64ULL && n_lia_vars <= 4096u);
}

static bool lia1_emit_bb_leaf(LiraBbState *bb, u32 leaf_idx, Lia1BbEmitWs *ws) {
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  const BbRawNode *nd = &bb->final_nodes[leaf_idx];
  u32 loff = nd->left_or_off;
  u32 *act_fids = tab->merge_cols;
  u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 k = lia1_clear_weights(pool, bb->leaf_weights + loff, bb->leaf_hyps + loff,
                             nd->right_or_len, act_fids, w_bi);
  if (k == 0u) { return false; }
  for (u32 p = 0u; p < k; p = p + 1u) {
    u32 hid = act_fids[p];
    const LiraHyp *h = &tab->hyps[hid];
    u32 fid = LIRA_NONE;
    if (h->flags == HYP_FLAG_ORIG) {
      for (u32 u = 0u; u < ws->m_orig; u = u + 1u) {
        if (bb->used_hyps[ws->root_uoff + u] == hid) { fid = u; break; }
      }
    } else if ((h->flags == HYP_FLAG_BB_UB || h->flags == HYP_FLAG_BB_LB) &&
               h->orig_n_terms == 1u) {
      u32 wv = tab->hyp_vars[h->orig_term_off];
      u32 wd = (h->flags == HYP_FLAG_BB_UB) ? 0u : 1u;
      u32 d = ws->depth;
      while (d > 0u) {
        d = d - 1u;
        if (ws->path_var[d] == wv && ws->path_dir[d] == wd &&
            bi_cmp(pool, ws->path_const[d], h->orig_const_bi) == 0) {
          fid = ws->path_fact[d];
          break;
        }
      }
    }
    if (fid == LIRA_NONE) { return false; }
    act_fids[p] = fid;
  }
  if (nd->floor_bi == BI_ONE) {
    if (k != 2u || nd->right_or_len != 2u) { return false; }
    u64 h01 = static_cast<u64>(bb->leaf_hyps[loff]) |
              (static_cast<u64>(bb->leaf_hyps[loff + 1u]) << 32ULL);
    u64 f01 = static_cast<u64>(act_fids[0u]) | (static_cast<u64>(act_fids[1u]) << 32ULL);
    lia1_emit_ceildiv2_ops(&ws->out, tab, h01, f01, static_cast<u64>(ws->cur_n_facts));
    ws->cur_n_facts = ws->cur_n_facts + 3u;
    if (ws->cur_n_facts > ws->peak_facts) { ws->peak_facts = ws->cur_n_facts; }
    return ws->out.err == 0u;
  }
  bool is_gcd = (nd->floor_bi != BI_ZERO);
  u32 fk_id = act_fids[0u];
  if (!(is_gcd && k == 1u && w_bi[0u] == BI_ONE)) {
    lia1_emit_farkas_op(&ws->out, pool, is_gcd ? 1ULL : 0ULL, act_fids, w_bi, k);
    fk_id = ws->cur_n_facts;
    ws->cur_n_facts = fk_id + 1u;
    if (ws->cur_n_facts > ws->peak_facts) { ws->peak_facts = ws->cur_n_facts; }
  }
  u32 unsat_id = fk_id;
  if (is_gcd) {
    lia1_emit_dvd1_op(&ws->out, pool, nd->floor_bi, static_cast<u64>(fk_id));
    unsat_id = ws->cur_n_facts;
    ws->cur_n_facts = unsat_id + 1u;
    if (ws->cur_n_facts > ws->peak_facts) { ws->peak_facts = ws->cur_n_facts; }
  }
  lia1_bb_put_u64(&ws->out, LIA_OP_UNSAT);
  lia1_bb_put_u64(&ws->out, static_cast<u64>(unsat_id));
  return ws->out.err == 0u;
}

u64 farkas_emit_lia1_bb(LiraBbState *bb, u8 *aux_dst, u64 aux_cap,
                        const LiraStepEmitReq *req, u32 *out_step6) {
  LiraTableau *tab = bb->tab;
  u32 n_fn = bb->n_final_nodes;
  if (n_fn < 2u || req->arith_sort == 1u || !lira_ensure_bipool(tab, 8192ULL)) { return 0ULL; }
  const BbRawNode *root = &bb->final_nodes[n_fn - 1u];
  u32 m = root->used_len;
  if (root->tag != BB_RAW_SPLIT || m == 0u || m > 65536u ||
      !lira_tab_ensure_merge(tab, tab->n_vars + m + bb->n_leaf_entries + 32u)) { return 0ULL; }
  u64 lp_len = lia1_emit_prob(tab, bb->used_hyps + root->used_off, m, req, aux_dst, aux_cap);
  if (lp_len == 0ULL || lp_len + 48ULL > aux_cap) { return 0ULL; }
  u32 n_lia_vars = rd_u32_le(aux_dst + 4ULL);
  u32 *raw_to_c = reinterpret_cast<u32 *>(tab->merge_rats2);

  u64 ws_mem = c0_calloc(tab->heap, 1ULL, sizeof(Lia1BbEmitWs));
  if (ws_mem == 0ULL) { return 0ULL; }
  Lia1BbEmitWs *ws = reinterpret_cast<Lia1BbEmitWs *>(ws_mem);
  ws->m_orig = m; ws->root_uoff = root->used_off;
  if (!lia1_prescan_bb(bb, n_lia_vars, ws)) { c0_free(tab->heap, ws_mem); return 0ULL; }

  BiPool *pool = tab->pool;
  u8 *cdst = aux_dst + lp_len;
  ws->out.dst = cdst; ws->out.cap = aux_cap - lp_len; ws->out.pos = 32ULL; ws->out.err = 0u;
  ws->cur_n_facts = m; ws->peak_facts = m;
  ws->dfs_node[0u] = n_fn - 1u; ws->dfs_phase[0u] = 0u;
  u32 sp = 1u; bool ok = true;

  while (sp > 0u && ok) {
    u32 idx = ws->dfs_node[sp - 1u]; u32 ph = ws->dfs_phase[sp - 1u];
    const BbRawNode *nd = &bb->final_nodes[idx];
    if (nd->tag == BB_RAW_LEAF) {
      ok = lia1_emit_bb_leaf(bb, idx, ws); sp = sp - 1u;
    } else if (ph == 0u) {
      if (ws->depth >= 256u || sp >= 258u || nd->split_var >= tab->n_vars ||
          raw_to_c[nd->split_var] == LIRA_NONE) { ok = false; break; }
      u64 neg_fl = bi_neg(pool, nd->floor_bi);
      if (neg_fl == BI_OOM) { ok = false; break; }
      lia1_bb_put_branch(&ws->out, pool, raw_to_c[nd->split_var], neg_fl);
      if (ws->out.err != 0u) { ok = false; break; }
      u32 saved_n = ws->cur_n_facts;
      ws->cur_n_facts = saved_n + 1u;
      if (ws->cur_n_facts > ws->peak_facts) { ws->peak_facts = ws->cur_n_facts; }
      ws->cur_bsp = ws->cur_bsp + 1u;
      if (ws->cur_bsp > ws->peak_bsp) { ws->peak_bsp = ws->cur_bsp; }
      ws->dfs_phase[sp - 1u] = 1u; ws->dfs_saved_n[sp - 1u] = saved_n;
      ws->path_var[ws->depth] = nd->split_var; ws->path_dir[ws->depth] = 0u;
      ws->path_fact[ws->depth] = saved_n; ws->path_const[ws->depth] = neg_fl;
      ws->depth = ws->depth + 1u;
      ws->dfs_node[sp] = nd->left_or_off; ws->dfs_phase[sp] = 0u; sp = sp + 1u;
    } else if (ph == 1u) {
      u64 ceil_b = bi_add(pool, nd->floor_bi, BI_ONE);
      if (ceil_b == BI_OOM || ws->depth == 0u || ws->cur_bsp == 0u || sp >= 258u) {
        ok = false; break;
      }
      u32 saved_n = ws->dfs_saved_n[sp - 1u];
      ws->cur_n_facts = saved_n + 1u; ws->cur_bsp = ws->cur_bsp - 1u;
      ws->dfs_phase[sp - 1u] = 2u;
      ws->path_var[ws->depth - 1u] = nd->split_var; ws->path_dir[ws->depth - 1u] = 1u;
      ws->path_fact[ws->depth - 1u] = saved_n; ws->path_const[ws->depth - 1u] = ceil_b;
      ws->dfs_node[sp] = nd->right_or_len; ws->dfs_phase[sp] = 0u; sp = sp + 1u;
    } else {
      ws->depth = ws->depth - 1u; sp = sp - 1u;
    }
  }
  u32 max_f = ws->peak_facts;
  u32 max_d = (ws->peak_bsp == 0u) ? 1u : ws->peak_bsp;
  u32 mode = ws->out.mode; u64 max_l = ws->max_limbs; u64 lc_len = ws->out.pos;
  c0_free(tab->heap, ws_mem);

  if (!ok || lp_len >= 0x100000000ULL || lc_len >= 0x100000000ULL ||
      (mode == 0u && (max_f > 65536u || max_d > 4096u)) ||
      (mode != 0u && (max_f > 4096u || max_d > 256u || max_l > 64ULL))) { return 0ULL; }
  wr_u64_le(cdst + 0ULL, LIA1_CERT_MAGIC64); wr_u64_le(cdst + 8ULL, (mode == 0u) ? 0ULL : 1ULL);
  wr_u64_le(cdst + 16ULL, static_cast<u64>(max_f));
  wr_u64_le(cdst + 24ULL,
            (mode == 0u) ? static_cast<u64>(max_d) : (max_l | (static_cast<u64>(max_d) << 32ULL)));
  return lia1_finish_step_aux(tab, lp_len | (lc_len << 32ULL), aux_dst, aux_cap, req, out_step6);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_multi_step "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

static bool cpcp_hyps_i52_ok(LiraTableau *tab, const u32 *hids, const BigRat *ws, u32 ne) {
  BiPool *pool = tab->pool;
  for (u32 k = 0u; k < ne; k = k + 1u) {
    if (br_is_zero(&ws[k])) { continue; }
    u32 hid = hids[k];
    if (hid >= tab->n_hyps) { return false; }
    const LiraHyp *h = &tab->hyps[hid];
    if (h->flags == HYP_FLAG_ORIG && h->dag_tid == LIRA_NONE) { return false; }
    if (!lia1_check_i52(pool, h->orig_const_bi, tab->limb_scr)) { return false; }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      if (!lia1_check_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
        return false;
      }
    }
  }
  return true;
}

static u64 write_lfk_vmap_ex(const LiraTableau *tab, u32 lfk_n_vars,
                             const LiraStepEmitReq *req, u8 *dst, u64 cap) {
  if (lfk_n_vars == 0u || tab->n_vars > tab->cap_merge) { return 0ULL; }
  u64 need = static_cast<u64>(lfk_n_vars + 1u) * 4ULL;
  if (need > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < need; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
  bool all_int = true;
  u32 mapped = 1u;
  for (u32 rv = 0u; rv < tab->n_vars; rv = rv + 1u) {
    u32 lv = tab->merge_cols2[rv];
    if (lv == LIRA_NONE) { continue; }
    if (lv == 0u || lv >= lfk_n_vars) { return 0ULL; }
    u32 tid = (req->var_tid_map != nullptr) ? req->var_tid_map[rv] : tab->var_dag_tid[rv];
    if (tid == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == static_cast<u8>(0u)) { all_int = false; }
    wr_u32_le(dst + static_cast<u64>(1u + lv) * 4ULL, tid);
    mapped = mapped + 1u;
  }
  if (mapped != lfk_n_vars) { return 0ULL; }
  u32 asort = (!all_int || req->arith_sort == 1u) ? 1u : 0u;
  wr_u32_le(dst + 0ULL, asort);
  wr_u32_le(dst + 4ULL, 0u);
  return need;
}

static u64 write_ord_vmap_ex(const LiraTableau *tab, u32 n_ord_vars,
                             const LiraStepEmitReq *req, u8 *dst, u64 cap) {
  if (n_ord_vars == 0u || n_ord_vars > tab->cap_merge) { return 0ULL; }
  u64 need = static_cast<u64>(n_ord_vars + 2u) * 4ULL;
  if (need > cap) { return 0ULL; }
  bool all_int = true;
  for (u32 ov = 0u; ov < n_ord_vars; ov = ov + 1u) {
    u32 rv = tab->merge_cols2[ov];
    if (rv >= tab->n_vars) { return 0ULL; }
    u32 tid = (req->var_tid_map != nullptr) ? req->var_tid_map[rv] : tab->var_dag_tid[rv];
    if (tid == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == static_cast<u8>(0u)) { all_int = false; }
    wr_u32_le(dst + static_cast<u64>(2u + ov) * 4ULL, tid);
  }
  u32 asort = (!all_int || req->arith_sort == 1u) ? 1u : 0u;
  wr_u32_le(dst + 0ULL, asort);
  wr_u32_le(dst + 4ULL, 0u);
  return need;
}

static u64 emit_bb_step_aux(LiraBbState *bb, u8 *aux_dst, u64 aux_cap,
                            const LiraStepEmitReq *req, u32 *out_step6) {
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  u32 n_fn = bb->n_final_nodes;
  u32 *meta3 = &tab->col_snap[0u];
  u32 abase = req->aux_base_off;
  if (req->arith_sort == 1u || n_fn == 0u || n_fn > bb->cap_compact || req->prob_lits == nullptr ||
      !lira_tab_ensure_merge(tab, n_fn + 16u)) { return 0ULL; }
  u32 *nd_h = tab->merge_cols;
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag == BB_RAW_LEAF) { nd_h[i] = 0u; continue; }
    if (nd->tag != BB_RAW_SPLIT || nd->left_or_off >= i || nd->right_or_len >= i) { return 0ULL; }
    u32 hl = nd_h[nd->left_or_off]; u32 hr = nd_h[nd->right_or_len];
    nd_h[i] = ((hl > hr) ? hl : hr) + 1u;
    if (nd_h[i] >= 31u || nd->split_var >= tab->n_vars ||
        (req->var_tid_map == nullptr && tab->var_dag_tid == nullptr)) { return 0ULL; }
    u32 vtid = (req->var_tid_map != nullptr) ? req->var_tid_map[nd->split_var]
                                             : tab->var_dag_tid[nd->split_var];
    if (vtid == LIRA_NONE) { return 0ULL; }
    u64 mag = 0ULL; u32 sgn = 0u;
    if (nd->floor_bi != BI_ZERO) {
      if (bi_limb_len(pool, nd->floor_bi) > 1ULL) { return 0ULL; }
      u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
      if ((hdr >> 1ULL) > 1ULL) { return 0ULL; }
      sgn = static_cast<u32>(hdr & 1ULL);
      mag = tab->limb_scr[16u];
      if (mag >= 0x10000000000000ULL) { return 0ULL; }
    }
    u32 flit = LIRA_NONE;
    for (u32 j = 0u; j < req->n_prob_lits; j = j + 1u) {
      if (req->prob_lits[j] == mag) { flit = j; break; }
    }
    if (flit == LIRA_NONE) { return 0ULL; }
    bb->compact_map[i] = flit;
    bb->compact_stk[i] = sgn;
  }
  u64 cur_aux = align8_up(static_cast<u64>(n_fn) * 24ULL);
  if (cur_aux > aux_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < cur_aux; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    u8 *trec = aux_dst + static_cast<u64>(i) * 24ULL;
    if (nd->tag == BB_RAW_LEAF) {
      if (cur_aux >= aux_cap ||
          !cpcp_hyps_i52_ok(tab, bb->leaf_hyps + nd->left_or_off,
                            bb->leaf_weights + nd->left_or_off, nd->right_or_len)) {
        return 0ULL;
      }
      u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + nd->left_or_off,
                                  bb->leaf_weights + nd->left_or_off,
                                  nd->right_or_len, aux_dst + cur_aux, aux_cap - cur_aux, meta3);
      if (flen == 0ULL) { return 0ULL; }
      u32 lfk_nv = rd_u32_le(aux_dst + cur_aux + 4ULL);
      u64 vlen = write_lfk_vmap_ex(tab, lfk_nv, req, aux_dst + cur_aux + flen,
                                   aux_cap - (cur_aux + flen));
      u64 next_aux = align8_up(cur_aux + flen + vlen);
      if (vlen == 0ULL || next_aux > aux_cap || rd_u32_le(aux_dst + cur_aux + flen) != 0u) {
        return 0ULL;
      }
      for (u64 z = cur_aux + flen + vlen; z < next_aux; z = z + 1ULL) {
        aux_dst[z] = static_cast<u8>(0u);
      }
      u32 lp_abs = abase + static_cast<u32>(cur_aux);
      wr_u32_le(trec + 0ULL,  0u);          wr_u32_le(trec + 4ULL,  lp_abs);
      wr_u32_le(trec + 8ULL,  meta3[0u]);   wr_u32_le(trec + 12ULL, lp_abs + meta3[0u]);
      wr_u32_le(trec + 16ULL, meta3[1u]);   wr_u32_le(trec + 20ULL, meta3[2u]);
      cur_aux = next_aux;
    } else {
      u32 vtid = (req->var_tid_map != nullptr) ? req->var_tid_map[nd->split_var]
                                               : tab->var_dag_tid[nd->split_var];
      wr_u32_le(trec + 0ULL,  1u);                  wr_u32_le(trec + 4ULL,  vtid);
      wr_u32_le(trec + 8ULL,  bb->compact_map[i]);  wr_u32_le(trec + 12ULL, bb->compact_stk[i]);
      wr_u32_le(trec + 16ULL, nd->left_or_off);     wr_u32_le(trec + 20ULL, nd->right_or_len);
    }
  }
  out_step6[0u] = STEP_OP_SUB_LIA; out_step6[1u] = 3u;
  out_step6[2u] = abase;           out_step6[3u] = n_fn;
  out_step6[4u] = n_fn - 1u;       out_step6[5u] = 0u;
  return cur_aux;
}

extern \"C\" u64 sundance_lira_emit_step_aux(u64 ctx_h, u8 *aux_dst, u64 aux_cap,
                                             const LiraStepEmitReq *req, u32 *out_step6) {
  if (ctx_h == 0ULL || aux_dst == nullptr || req == nullptr || out_step6 == nullptr) {
    return 0ULL;
  }
  if ((req->aux_base_off & 7u) != 0u) { return 0ULL; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab;
  u32 n_fn = bb->n_final_nodes;
  if (n_fn == 0u && tab->has_conflict == 0u) { return 0ULL; }
  u32 n_splits = 0u;
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (bb->final_nodes[i].tag == BB_RAW_SPLIT) { n_splits = n_splits + 1u; }
  }
  if (n_splits > 0u) {
    if (tab->allow_cutsat != 0u && req->arith_sort != 1u) {
      u64 l1 = farkas_emit_lia1_bb(bb, aux_dst, aux_cap, req, out_step6);
      if (l1 > 0ULL) { return l1; }
    }
    return emit_bb_step_aux(bb, aux_dst, aux_cap, req, out_step6);
  }
  if (tab->has_gcd_conflict != 0u || (n_fn == 1u && bb->final_nodes[0u].floor_bi != BI_ZERO)) {
    return farkas_emit_lia1_gcd(bb, aux_dst, aux_cap, req, out_step6);
  }
  u32 *meta3 = &tab->col_snap[0u];
  u32 abase = req->aux_base_off;
  const u32 *hids = (n_fn == 1u) ? (bb->leaf_hyps + bb->final_nodes[0u].left_or_off)
                                 : tab->conf_hyps;
  BigRat *ws = (n_fn == 1u) ? (bb->leaf_weights + bb->final_nodes[0u].left_or_off)
                            : tab->conf_weights;
  u32 ne = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  if (!cpcp_hyps_i52_ok(tab, hids, ws, ne)) { return 0ULL; }
  tab->is_inexact = (req->arith_sort == 1u) ? 1u : 0u;
  bool ord_ok = (req->allow_ord1 != 0u);
  for (u32 k = 0u; k < ne && ord_ok; k = k + 1u) {
    if (br_is_zero(&ws[k])) { continue; }
    if (tab->hyps[hids[k]].kind == HYP_EQ) { ord_ok = false; }
  }
  if (ord_ok) {
    u64 olen = farkas_try_emit_ord1(tab, hids, ws, ne, aux_dst, aux_cap);
    if (olen > 0ULL) {
      u32 n_ov = rd_u32_le(aux_dst + 4ULL);
      u64 vlen = write_ord_vmap_ex(tab, n_ov, req, aux_dst + olen, aux_cap - olen);
      u64 tot = align8_up(olen + vlen);
      if (vlen > 0ULL && tot <= aux_cap) {
        for (u64 z = olen + vlen; z < tot; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }
        out_step6[0u] = STEP_OP_SUB_LFK | (1u << 16u); out_step6[1u] = 4u;
        out_step6[2u] = abase; out_step6[3u] = static_cast<u32>(olen);
        out_step6[4u] = 0u;    out_step6[5u] = 0u;
        tab->is_inexact = 0u;
        return tot;
      }
    }
  }
  u64 flen = farkas_emit_lfk1(tab, hids, ws, ne, aux_dst, aux_cap, meta3);
  tab->is_inexact = 0u;
  if (flen == 0ULL) { return 0ULL; }
  u32 lfk_nv = rd_u32_le(aux_dst + 4ULL);
  u64 vlen = write_lfk_vmap_ex(tab, lfk_nv, req, aux_dst + flen, aux_cap - flen);
  u64 tot = align8_up(flen + vlen);
  if (vlen == 0ULL || tot > aux_cap) { return 0ULL; }
  for (u64 z = flen + vlen; z < tot; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }
  out_step6[0u] = STEP_OP_SUB_LFK; out_step6[1u] = 4u;
  out_step6[2u] = abase;           out_step6[3u] = meta3[0u];
  out_step6[4u] = abase + meta3[0u]; out_step6[5u] = meta3[1u];
  return tot;
}

extern \"C\" u32 sundance_lira_get_bb_node(u64 ctx_h, u32 node_idx,
                                           u32 *out_info5, u64 *out_mag) {
  if (ctx_h == 0ULL) { return 0u; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab;
  if (out_info5 == nullptr || out_mag == nullptr || node_idx >= bb->n_final_nodes) {
    return bb->n_final_nodes;
  }
  BbRawNode *nd = &bb->final_nodes[node_idx];
  if (nd->tag == BB_RAW_LEAF) {
    out_info5[0u] = 0u; out_info5[1u] = 0u; out_info5[2u] = 0u;
    out_info5[3u] = 0u; out_info5[4u] = 0u; *out_mag = 0ULL;
    return bb->n_final_nodes;
  }
  u64 mag = 0ULL; u32 sgn = 0u;
  if (nd->floor_bi != BI_ZERO) {
    if (bi_limb_len(tab->pool, nd->floor_bi) > 1ULL) { return 0u; }
    u64 hdr = bi_unpack_mag(tab->pool, nd->floor_bi, &tab->limb_scr[16u]);
    if ((hdr >> 1ULL) > 1ULL) { return 0u; }
    sgn = static_cast<u32>(hdr & 1ULL);
    mag = tab->limb_scr[16u];
    if (mag >= 0x10000000000000ULL) { return 0u; }
  }
  u32 vtid = (nd->split_var < tab->n_vars) ? tab->var_dag_tid[nd->split_var] : LIRA_NONE;
  out_info5[0u] = 1u; out_info5[1u] = vtid;
  out_info5[2u] = nd->left_or_off; out_info5[3u] = nd->right_or_len;
  out_info5[4u] = sgn; *out_mag = mag;
  return bb->n_final_nodes;
}

extern \"C\" u64 sundance_lira_emit_bb_leaf_aux(u64 ctx_h, u32 leaf_idx, u8 *aux_dst, u64 aux_cap,
                                                const LiraStepEmitReq *req, u32 *out_step6) {
  if (ctx_h == 0ULL || aux_dst == nullptr || req == nullptr || out_step6 == nullptr ||
      (req->aux_base_off & 7u) != 0u) { return 0ULL; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  if (leaf_idx >= bb->n_final_nodes || bb->final_nodes[leaf_idx].tag != BB_RAW_LEAF) {
    return 0ULL;
  }
  LiraTableau *tab = bb->tab;
  BbRawNode *nd = &bb->final_nodes[leaf_idx];
  if (!cpcp_hyps_i52_ok(tab, bb->leaf_hyps + nd->left_or_off,
                        bb->leaf_weights + nd->left_or_off, nd->right_or_len)) {
    return 0ULL;
  }
  u32 *meta3 = &tab->col_snap[0u];
  u32 abase = req->aux_base_off;
  tab->is_inexact = (req->arith_sort == 1u) ? 1u : 0u;
  u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + nd->left_or_off,
                              bb->leaf_weights + nd->left_or_off,
                              nd->right_or_len, aux_dst, aux_cap, meta3);
  tab->is_inexact = 0u;
  if (flen == 0ULL) { return 0ULL; }
  u32 lfk_nv = rd_u32_le(aux_dst + 4ULL);
  u64 vlen = write_lfk_vmap_ex(tab, lfk_nv, req, aux_dst + flen, aux_cap - flen);
  u64 tot = align8_up(flen + vlen);
  if (vlen == 0ULL || tot > aux_cap) { return 0ULL; }
  for (u64 z = flen + vlen; z < tot; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }
  out_step6[0u] = STEP_OP_SUB_LFK; out_step6[1u] = 4u;
  out_step6[2u] = abase;           out_step6[3u] = meta3[0u];
  out_step6[4u] = abase + meta3[0u]; out_step6[5u] = meta3[1u];
  return tot;
}

extern \"C\" u32 sundance_lira_unpack_rat_limbs(u64 ctx_h, const BigRat *val,
                                                u64 *num_dst, u64 *den_dst,
                                                u32 cap_limbs, u32 *out_meta3) {
  if (ctx_h == 0ULL || val == nullptr || num_dst == nullptr || den_dst == nullptr ||
      out_meta3 == nullptr || cap_limbs == 0u) { return 0u; }
  BiPool *pool = reinterpret_cast<LiraBbState *>(ctx_h)->tab->pool;
  if (val->num == BI_ZERO) {
    den_dst[0u] = 1ULL;
    out_meta3[0u] = 0u; out_meta3[1u] = 0u; out_meta3[2u] = 1u;
    return 1u;
  }
  u64 n_nl = bi_limb_len(pool, val->num);
  u64 d_nl = bi_limb_len(pool, val->den);
  if (n_nl == 0ULL || d_nl == 0ULL || n_nl > static_cast<u64>(cap_limbs) ||
      d_nl > static_cast<u64>(cap_limbs)) { return 0u; }
  u64 nhdr = bi_unpack_mag(pool, val->num, num_dst);
  u64 dhdr = bi_unpack_mag(pool, val->den, den_dst);
  out_meta3[0u] = static_cast<u32>(nhdr & 1ULL);
  out_meta3[1u] = static_cast<u32>(nhdr >> 1ULL);
  out_meta3[2u] = static_cast<u32>(dhdr >> 1ULL);
  return 1u;
}

extern \"C\" u64 sundance_lira_write_rat_entry(u64 ctx_h, u32 sym_and_sort, const BigRat *val,
                                               u8 *dst, u64 cap) {
  if (ctx_h == 0ULL || dst == nullptr || cap < 16ULL) { return 0ULL; }
  u32 sym_id = sym_and_sort & 0x0FFFFFFFu;
  u32 sk = sym_and_sort >> 28u;
  if (sk == 0u) {
    u32 bval = (val != nullptr && val->num != BI_ZERO) ? 1u : 0u;
    wr_u32_le(dst + 0ULL, sym_id);
    wr_u32_le(dst + 4ULL, 0u);
    wr_u32_le(dst + 8ULL, bval);
    wr_u32_le(dst + 12ULL, 0u);
    return 16ULL;
  }
  if (val == nullptr) { return 0ULL; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  BiPool *pool = tab->pool;
  if (val->num == BI_ZERO) {
    if (cap < 24ULL) { return 0ULL; }
    wr_u32_le(dst + 0ULL, sym_id);
    wr_u32_le(dst + 4ULL, sk);
    wr_u32_le(dst + 8ULL, 0u);
    wr_u32_le(dst + 12ULL, 1u);
    wr_u64_le(dst + 16ULL, 1ULL);
    return 24ULL;
  }
  u64 n_nl = bi_limb_len(pool, val->num);
  u64 d_nl = bi_limb_len(pool, val->den);
  if (n_nl == 0ULL || d_nl == 0ULL || n_nl + d_nl > 512ULL) { return 0ULL; }
  u64 need = 16ULL + (n_nl + d_nl) * 8ULL;
  if (need > cap) { return 0ULL; }
  u64 nhdr = bi_unpack_mag(pool, val->num, &tab->limb_scr[0u]);
  u64 dhdr = bi_unpack_mag(pool, val->den, &tab->limb_scr[512u]);
  u32 s_nn = static_cast<u32>(nhdr >> 1ULL) | (((nhdr & 1ULL) != 0ULL) ? 0x80000000u : 0u);
  u32 n_dn = static_cast<u32>(dhdr >> 1ULL);
  wr_u64_le(dst + 0ULL, sym_id | (static_cast<u64>(sk) << 32ULL));
  wr_u64_le(dst + 8ULL, s_nn | (static_cast<u64>(n_dn) << 32ULL));
  u64 off = 16ULL;
  for (u64 i = 0ULL; i < (nhdr >> 1ULL); i = i + 1ULL) {
    wr_u64_le(dst + off, tab->limb_scr[i]); off = off + 8ULL;
  }
  for (u64 i = 0ULL; i < (dhdr >> 1ULL); i = i + 1ULL) {
    wr_u64_le(dst + off, tab->limb_scr[512ULL + i]); off = off + 8ULL;
  }
  return off;
}

extern \"C\" u32 sundance_lira_get_conf_big_sum(u64 ctx_h, u32 *out_vtids, i64 *out_w,
                                                u32 max_v, i64 *out_ble) {
  if (ctx_h == 0ULL || out_vtids == nullptr || out_w == nullptr || out_ble == nullptr) {
    return 0u;
  }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab; BiPool *pool = tab->pool; u32 n_fn = bb->n_final_nodes;
  if (n_fn > 1u || (n_fn == 1u && bb->final_nodes[0u].tag != BB_RAW_LEAF) ||
      tab->has_gcd_conflict != 0u || (n_fn == 1u && bb->final_nodes[0u].floor_bi != BI_ZERO)) {
    return 0u;
  }
  u32 loff = (n_fn == 1u) ? bb->final_nodes[0u].left_or_off : 0u;
  const u32 *hids = (n_fn == 1u) ? (bb->leaf_hyps + loff) : tab->conf_hyps;
  BigRat *ws = (n_fn == 1u) ? (bb->leaf_weights + loff) : tab->conf_weights;
  u32 ne = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  if (ne == 0u || !lira_ensure_bipool(tab, 4096ULL) ||
      !lira_tab_ensure_merge(tab, tab->n_vars + ne + 32u)) { return 0u; }
  u32 *act = tab->merge_cols; u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 m = lia1_clear_weights(pool, ws, hids, ne, act, w_bi);
  if (m == 0u) { return 0u; }
  u64 rem_csum = BI_ZERO; u64 big_csum = BI_ZERO; bool has_strict = false; u32 n_big = 0u;
  for (u32 i = 0u; i < m; i = i + 1u) {
    const LiraHyp *h = &tab->hyps[act[i]];
    u64 pc = bi_mul(pool, w_bi[i], h->orig_const_bi);
    if (pc == BI_OOM) { return 0u; }
    if (h->flags == HYP_FLAG_ORIG && h->dag_tid == LIRA_NONE) {
      if (h->kind != HYP_EQ || h->orig_n_terms != 1u || n_big >= max_v ||
          tab->hyp_coeffs[h->orig_term_off] != BI_ONE) { return 0u; }
      u32 rv = tab->hyp_vars[h->orig_term_off];
      if (rv >= tab->n_vars || tab->var_dag_tid[rv] == LIRA_NONE ||
          !lia1_check_i52(pool, w_bi[i], tab->limb_scr) || tab->limb_scr[0u] >= (1ULL << 46ULL)) {
        return 0u;
      }
      out_vtids[n_big] = tab->var_dag_tid[rv];
      out_w[n_big] = static_cast<i64>(tab->limb_scr[1u]);
      n_big = n_big + 1u; big_csum = bi_add(pool, big_csum, pc);
      if (big_csum == BI_OOM) { return 0u; }
    } else {
      if (h->dag_tid == LIRA_NONE || (h->kind != HYP_EQ && bi_is_neg(pool, w_bi[i]) != 0ULL) ||
          !lia1_check_i52(pool, h->orig_const_bi, tab->limb_scr)) { return 0u; }
      for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
        if (!lia1_check_i52(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
          return 0u;
        }
      }
      if (h->kind == HYP_LT) { has_strict = true; }
      rem_csum = bi_add(pool, rem_csum, pc);
      if (rem_csum == BI_OOM) { return 0u; }
    }
  }
  if (n_big == 0u || !lia1_check_i52(pool, rem_csum, tab->limb_scr) ||
      tab->limb_scr[0u] >= (1ULL << 50ULL)) { return 0u; }
  i64 ble = (has_strict ? 0LL : 1LL) - static_cast<i64>(tab->limb_scr[1u]);
  u64 ble_bi = bi_from_i64(pool, ble);
  if (ble_bi == BI_OOM || bi_cmp(pool, ble_bi, big_csum) > 0) { return 0u; }
  *out_ble = ble;
  return n_big;
}

extern \"C\" u32 sundance_lira_subst_conf_taut(u64 ctx_h, u32 taut_hid) {
  if (ctx_h == 0ULL) { return 0u; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab; BiPool *pool = tab->pool;
  if (taut_hid >= tab->n_hyps || taut_hid >= tab->cap_hyps) { return 0u; }
  u32 n_fn = bb->n_final_nodes;
  if (n_fn > 1u || (n_fn == 1u && bb->final_nodes[0u].tag != BB_RAW_LEAF)) { return 0u; }
  u32 loff = (n_fn == 1u) ? bb->final_nodes[0u].left_or_off : 0u;
  const u32 *hids = (n_fn == 1u) ? (bb->leaf_hyps + loff) : tab->conf_hyps;
  BigRat *ws = (n_fn == 1u) ? (bb->leaf_weights + loff) : tab->conf_weights;
  u32 ne = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  if (ne == 0u || ne > 0x0FFFFFFFu || !lira_tab_ensure_merge(tab, ne + 16u)) { return 0u; }
  u32 *act = tab->merge_cols; u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 m = lia1_clear_weights(pool, ws, hids, ne, act, w_bi);
  if (m == 0u || m >= tab->cap_conf || m >= tab->cap_hyps) { return 0u; }
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (act[i] >= tab->n_hyps || act[i] >= tab->cap_hyps) { return 0u; }
  }
  u32 out_k = 0u;
  for (u32 i = 0u; i < m; i = i + 1u) {
    if (tab->hyps[act[i]].dag_tid == LIRA_NONE) { continue; }
    tab->conf_hyps[out_k] = act[i];
    tab->conf_weights[out_k].num = w_bi[i]; tab->conf_weights[out_k].den = BI_ONE;
    out_k = out_k + 1u;
  }
  tab->conf_hyps[out_k] = taut_hid;
  tab->conf_weights[out_k].num = BI_ONE; tab->conf_weights[out_k].den = BI_ONE;
  tab->n_conf = out_k + 1u; lra_mark_conflict_at(tab, tab->decision_level); bb->n_final_nodes = 0u;
  return 1u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_lrat_close "
#include \"sundance_p1_5_farkas.hpp\"
namespace sundance::lira {
struct LiraLratSt {
  C0Heap *heap;
  u32 mv, nc, next_cid, max_cl, pool_len, pool_cap, trail_len, qhead, unit_qhead, n_units;
  u32 dec_lvl, lrn_len, hsz, act_inc, oom;
  u32 *cl_off, *cl_len, *var_lvl, *var_rsn, *w_head, *w_next, *unit_cids, *vheap, *hpos, *act;
  i32 *lit_pool, *trail, *learned;
  i8  *vals, *phase;
  u8  *seen, *res_d, *prf_out;
  u64 prf_pos, prf_cap;
};
static inline u32 abs_i32_u(i32 x) { return static_cast<u32>((x > 0) ? x : -x); }
static inline u32 ll_lidx(i32 l) { return (abs_i32_u(l) << 1u) | ((l < 0) ? 1u : 0u); }
static inline void ll_watch_push(LiraLratSt *g, i32 l, u32 ent) {
  u32 li = ll_lidx(l); g->w_next[ent] = g->w_head[li]; g->w_head[li] = ent;
}
static inline void ll_hswap(LiraLratSt *g, u32 i, u32 j) {
  u32 vi = g->vheap[i]; u32 vj = g->vheap[j];
  g->vheap[i] = vj; g->vheap[j] = vi; g->hpos[vj] = i; g->hpos[vi] = j;
}
static inline void ll_hup(LiraLratSt *g, u32 idx) {
  while (idx > 1u && g->act[g->vheap[idx >> 1u]] < g->act[g->vheap[idx]]) {
    ll_hswap(g, idx >> 1u, idx); idx = idx >> 1u;
  }
}
static inline void ll_hdown(LiraLratSt *g, u32 idx) {
  while ((idx << 1u) <= g->hsz) {
    u32 c = idx << 1u;
    if (c + 1u <= g->hsz && g->act[g->vheap[c + 1u]] > g->act[g->vheap[c]]) { c = c + 1u; }
    if (g->act[g->vheap[idx]] >= g->act[g->vheap[c]]) { break; }
    ll_hswap(g, idx, c); idx = c;
  }
}
static inline void ll_hpush(LiraLratSt *g, u32 v) {
  if (g->hpos[v] == 0u) {
    g->hsz = g->hsz + 1u; g->vheap[g->hsz] = v; g->hpos[v] = g->hsz; ll_hup(g, g->hsz);
  }
}
static inline void ll_bump(LiraLratSt *g, u32 v) {
  g->act[v] = g->act[v] + g->act_inc;
  if (g->act[v] > 0x3FFFFFFFu) {
    for (u32 i = 1u; i <= g->mv; i = i + 1u) { g->act[i] = g->act[i] >> 12u; }
    g->act_inc = (g->act_inc >> 12u) + 1u;
  }
  if (g->hpos[v] != 0u) { ll_hup(g, g->hpos[v]); }
}
static void ll_free_pages(LiraLratSt *g) {
  C0Heap *h = g->heap;
  if (g->prf_out != nullptr) { c0_free(h, reinterpret_cast<u64>(g->prf_out)); }
  if (g->lit_pool != nullptr) { c0_free(h, reinterpret_cast<u64>(g->lit_pool)); }
  if (g->w_next != nullptr) { c0_free(h, reinterpret_cast<u64>(g->w_next)); }
  if (g->unit_cids != nullptr) { c0_free(h, reinterpret_cast<u64>(g->unit_cids)); }
  if (g->cl_len != nullptr) { c0_free(h, reinterpret_cast<u64>(g->cl_len)); }
  if (g->cl_off != nullptr) { c0_free(h, reinterpret_cast<u64>(g->cl_off)); }
}
static void ll_emit_b(LiraLratSt *g, u8 b) {
  if (g->oom != 0u) { return; }
  if (g->prf_pos >= g->prf_cap) {
    u64 nc = g->prf_cap * 2ULL;
    if (nc == 0ULL || nc > 0x20000000ULL) { g->oom = 1u; return; }
    u64 np = c0_realloc(g->heap, reinterpret_cast<u64>(g->prf_out), nc);
    if (np == 0ULL) { g->oom = 1u; return; }
    g->prf_out = reinterpret_cast<u8 *>(np); g->prf_cap = nc;
  }
  g->prf_out[g->prf_pos] = b; g->prf_pos = g->prf_pos + 1ULL;
}
static bool ll_ensure_cl_pool(LiraLratSt *g, u32 add_lits) {
  if (g->next_cid >= g->max_cl) {
    u64 oc = static_cast<u64>(g->max_cl); u64 nc = (oc < 64ULL) ? 64ULL : (oc * 2ULL);
    if (nc > 0x1FFFFFFFULL) { return false; }
    u64 p0 = c0_realloc(g->heap, reinterpret_cast<u64>(g->cl_off), nc * 4ULL);
    if (p0 == 0ULL) { return false; } g->cl_off = reinterpret_cast<u32 *>(p0);
    u64 p1 = c0_realloc(g->heap, reinterpret_cast<u64>(g->cl_len), nc * 4ULL);
    if (p1 == 0ULL) { return false; } g->cl_len = reinterpret_cast<u32 *>(p1);
    u64 p2 = c0_realloc(g->heap, reinterpret_cast<u64>(g->unit_cids), nc * 4ULL);
    if (p2 == 0ULL) { return false; } g->unit_cids = reinterpret_cast<u32 *>(p2);
    u64 p3 = c0_realloc(g->heap, reinterpret_cast<u64>(g->w_next), (nc * 2ULL + 2ULL) * 4ULL);
    if (p3 == 0ULL) { return false; } g->w_next = reinterpret_cast<u32 *>(p3);
    for (u64 z = oc * 2ULL + 2ULL; z < nc * 2ULL + 2ULL; z = z + 1ULL) { g->w_next[z] = 0u; }
    g->max_cl = static_cast<u32>(nc);
  }
  u64 need = static_cast<u64>(g->pool_len) + static_cast<u64>(add_lits);
  if (need > 0x1FFFFFFFULL) { return false; }
  if (need > static_cast<u64>(g->pool_cap)) {
    u64 nc = (g->pool_cap == 0u) ? 64ULL : (static_cast<u64>(g->pool_cap) * 2ULL);
    while (nc < need) { nc = nc * 2ULL; }
    if (nc > 0x1FFFFFFFULL) { nc = 0x1FFFFFFFULL; }
    u64 pl = c0_realloc(g->heap, reinterpret_cast<u64>(g->lit_pool), nc * 4ULL);
    if (pl == 0ULL) { return false; }
    g->lit_pool = reinterpret_cast<i32 *>(pl); g->pool_cap = static_cast<u32>(nc);
  }
  return true;
}
static inline void ll_emit_leb(LiraLratSt *g, u64 v) {
  while (v >= 128ULL) { ll_emit_b(g, static_cast<u8>((v & 127ULL) | 128ULL)); v = v >> 7ULL; }
  ll_emit_b(g, static_cast<u8>(v));
}
static inline void ll_emit_lit(LiraLratSt *g, i32 l) {
  u64 mag = static_cast<u64>(static_cast<u32>((l > 0) ? l : -l));
  ll_emit_leb(g, (mag << 1ULL) | ((l > 0) ? 0ULL : 1ULL));
}
static inline i8 ll_val(const LiraLratSt *g, i32 l) {
  i8 v = g->vals[abs_i32_u(l)]; return (l > 0) ? v : static_cast<i8>(-v);
}
static inline void ll_assign(LiraLratSt *g, i32 l, u32 lvl, u32 rsn) {
  u32 v = abs_i32_u(l); i8 sv = (l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  g->vals[v] = sv; g->phase[v] = sv; g->var_lvl[v] = lvl; g->var_rsn[v] = rsn;
  g->trail[g->trail_len] = l; g->trail_len = g->trail_len + 1u;
}
static u32 ll_bcp(LiraLratSt *g) {
  while (g->unit_qhead < g->n_units) {
    u32 ucid = g->unit_cids[g->unit_qhead]; g->unit_qhead = g->unit_qhead + 1u;
    i32 ul = g->lit_pool[g->cl_off[ucid]]; i8 uv = ll_val(g, ul);
    if (uv < static_cast<i8>(0)) { return ucid; }
    if (uv == static_cast<i8>(0)) { ll_assign(g, ul, 0u, ucid); }
  }
  while (g->qhead < g->trail_len) {
    i32 flit = -g->trail[g->qhead]; g->qhead = g->qhead + 1u;
    u32 li = ll_lidx(flit);
    u32 cur = g->w_head[li]; g->w_head[li] = 0u; u32 *tail_p = &g->w_head[li];
    while (cur != 0u) {
      u32 nxt = g->w_next[cur]; u32 cid = cur >> 1u; u32 side = cur & 1u;
      u32 off = g->cl_off[cid]; u32 len = g->cl_len[cid];
      i32 other = g->lit_pool[off + (1u - side)]; i8 ov = ll_val(g, other);
      if (ov > static_cast<i8>(0)) {
        *tail_p = cur; g->w_next[cur] = 0u; tail_p = &g->w_next[cur]; cur = nxt; continue;
      }
      u32 found_k = 0u;
      for (u32 k = 2u; k < len; k = k + 1u) {
        if (ll_val(g, g->lit_pool[off + k]) >= static_cast<i8>(0)) { found_k = k; break; }
      }
      if (found_k != 0u) {
        i32 nl = g->lit_pool[off + found_k];
        g->lit_pool[off + found_k] = g->lit_pool[off + side];
        g->lit_pool[off + side] = nl;
        ll_watch_push(g, nl, cur); cur = nxt; continue;
      }
      *tail_p = cur; g->w_next[cur] = 0u; tail_p = &g->w_next[cur];
      if (ov < static_cast<i8>(0)) { *tail_p = nxt; return cid; }
      ll_assign(g, other, g->dec_lvl, cid); cur = nxt;
    }
  }
  return 0u;
}
static bool ll_analyze(LiraLratSt *g, u32 confl_cid) {
  for (u32 v = 1u; v <= g->mv; v = v + 1u) { g->seen[v] = 0u; g->res_d[v] = 0u; }
  u32 coff = g->cl_off[confl_cid]; u32 clen = g->cl_len[confl_cid];
  if (g->dec_lvl == 0u) {
    for (u32 k = 0u; k < clen; k = k + 1u) { g->seen[abs_i32_u(g->lit_pool[coff + k])] = 1u; }
    u32 ti = g->trail_len;
    while (ti > 0u) {
      ti = ti - 1u; u32 v = abs_i32_u(g->trail[ti]); u32 rsn = g->var_rsn[v];
      if (g->seen[v] != 0u && rsn != 0u) {
        u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
        for (u32 j = 0u; j < rl; j = j + 1u) { g->seen[abs_i32_u(g->lit_pool[ro + j])] = 1u; }
      }
    }
    ll_emit_b(g, 97u); ll_emit_leb(g, static_cast<u64>(g->next_cid) << 1ULL); ll_emit_b(g, 0u);
    for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
      u32 v = abs_i32_u(g->trail[t]);
      if (g->seen[v] != 0u && g->var_rsn[v] != 0u) {
        ll_emit_leb(g, static_cast<u64>(g->var_rsn[v]) << 1ULL);
      }
    }
    ll_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); ll_emit_b(g, 0u);
    g->next_cid = g->next_cid + 1u; return g->oom == 0u;
  }
  u32 open_d = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = abs_i32_u(g->lit_pool[coff + k]);
    if (g->seen[v] == 0u) {
      g->seen[v] = 1u; ll_bump(g, v);
      if (g->var_lvl[v] == g->dec_lvl) { open_d += 1u; }
    }
  }
  i32 uip = 0; u32 ti = g->trail_len;
  while (ti > 0u) {
    ti = ti - 1u; i32 tl = g->trail[ti]; u32 v = abs_i32_u(tl);
    if (g->seen[v] == 0u || g->var_lvl[v] != g->dec_lvl) { continue; }
    if (open_d <= 1u) { uip = tl; break; }
    g->res_d[v] = 1u; open_d = open_d - 1u; u32 rsn = g->var_rsn[v];
    if (rsn != 0u) {
      u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = abs_i32_u(g->lit_pool[ro + j]);
        if (g->seen[qv] == 0u) {
          g->seen[qv] = 1u; ll_bump(g, qv);
          if (g->var_lvl[qv] == g->dec_lvl) { open_d = open_d + 1u; }
        }
      }
    }
  }
  if (uip == 0) { return false; }
  g->act_inc = g->act_inc + (g->act_inc >> 4u) + 1u;
  u32 zt = g->trail_len;
  while (zt > 0u) {
    zt = zt - 1u; u32 v = abs_i32_u(g->trail[zt]);
    if (g->var_lvl[v] == 0u && g->seen[v] != 0u && g->var_rsn[v] != 0u) {
      u32 ro = g->cl_off[g->var_rsn[v]]; u32 rl = g->cl_len[g->var_rsn[v]];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = abs_i32_u(g->lit_pool[ro + j]);
        if (g->var_lvl[qv] == 0u) { g->seen[qv] = 1u; }
      }
    }
  }
  g->learned[0] = -uip; g->lrn_len = 1u; u32 bt = 0u; u32 bt_pos = 1u;
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    i32 tl = g->trail[t]; u32 v = abs_i32_u(tl); u32 lv = g->var_lvl[v];
    if (g->seen[v] != 0u && lv > 0u && lv < g->dec_lvl) {
      if (lv > bt) { bt = lv; bt_pos = g->lrn_len; }
      g->learned[g->lrn_len] = -tl; g->lrn_len = g->lrn_len + 1u;
    }
  }
  if (g->lrn_len > 2u && bt_pos != 1u) {
    i32 sw = g->learned[1]; g->learned[1] = g->learned[bt_pos]; g->learned[bt_pos] = sw;
  }
  if (!ll_ensure_cl_pool(g, g->lrn_len)) { return false; }
  u32 ncid = g->next_cid; g->next_cid = ncid + 1u;
  ll_emit_b(g, 97u); ll_emit_leb(g, static_cast<u64>(ncid) << 1ULL);
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { ll_emit_lit(g, g->learned[j]); }
  ll_emit_b(g, 0u);
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    u32 v = abs_i32_u(g->trail[t]); u32 rsn = g->var_rsn[v];
    if (rsn != 0u && ((g->var_lvl[v] == 0u && g->seen[v] != 0u) ||
                      (g->var_lvl[v] == g->dec_lvl && g->res_d[v] != 0u))) {
      ll_emit_leb(g, static_cast<u64>(rsn) << 1ULL);
    }
  }
  ll_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); ll_emit_b(g, 0u);
  if (g->oom != 0u) { return false; }
  u32 poff = g->pool_len; g->cl_off[ncid] = poff; g->cl_len[ncid] = g->lrn_len;
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { g->lit_pool[poff + j] = g->learned[j]; }
  g->pool_len = poff + g->lrn_len;
  if (g->lrn_len == 1u) {
    g->unit_cids[g->n_units] = ncid; g->n_units = g->n_units + 1u; g->unit_qhead = g->n_units;
  } else {
    ll_watch_push(g, g->lit_pool[poff], ncid << 1u);
    ll_watch_push(g, g->lit_pool[poff + 1u], (ncid << 1u) | 1u);
  }
  while (g->trail_len > 0u) {
    u32 tv = abs_i32_u(g->trail[g->trail_len - 1u]);
    if (g->var_lvl[tv] <= bt) { break; }
    g->vals[tv] = static_cast<i8>(0); g->var_lvl[tv] = 0u; g->var_rsn[tv] = 0u;
    g->trail_len = g->trail_len - 1u; ll_hpush(g, tv);
  }
  if (g->qhead > g->trail_len) { g->qhead = g->trail_len; } g->dec_lvl = bt;
  ll_assign(g, -uip, bt, ncid);
  return true;
}
static u64 ll_put_dec(u8 *dst, u64 cap, u64 pos, u32 val) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u32 div = 1u;
  while (val / 10u >= div) { div = div * 10u; }
  while (div > 0u) {
    u32 d = val / div;
    if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    dst[pos] = static_cast<u8>(48u + d);
    pos = pos + 1ULL; val = val - d * div; div = div / 10u;
  }
  return pos;
}
static u64 ll_write_dimacs(const LiraCpcpCloseReq *req, u8 *dst, u64 cap) {
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = ll_put_dec(dst, cap, 6ULL, req->n_vars);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = ll_put_dec(dst, cap, pos + 1ULL, req->n_clauses);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < req->n_clauses; ci = ci + 1u) {
    u32 off = req->cl_off[ci]; u32 len = req->cl_len[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      i32 l = req->cl_lits[off + j];
      if (l < 0) { if (pos >= cap) { return 0ULL; } dst[pos] = 45u; pos = pos + 1ULL; l = -l; }
      pos = ll_put_dec(dst, cap, pos, static_cast<u32>(l));
      if (pos + 1ULL >= cap) { return 0ULL; }
      dst[pos] = 32u; pos = pos + 1ULL;
    }
    if (pos + 2ULL > cap) { return 0ULL; }
    dst[pos] = 48u; dst[pos + 1ULL] = 10u; pos = pos + 2ULL;
  }
  return pos;
}
static u64 ll_format_lrat_cert(const LiraLratSt *g, const LiraCpcpCloseReq *req,
                               u8 *out_cert, u64 out_cap) {
  u32 mv = req->n_vars; u32 n_prior = req->n_steps;
  u32 pos_w = 0u; u32 depth = 0u; u32 max_d = 0u; u32 n_live = 0u;
  for (u32 s = 0u; s < n_prior; s = s + 1u) {
    if (pos_w + 4u > req->n_step_words) { return 0ULL; }
    u32 opc = req->step_words[pos_w] & 0xFFFFu;
    u32 np = req->step_words[pos_w + 2u]; u32 na = req->step_words[pos_w + 3u];
    if (static_cast<u64>(pos_w) + 4ULL + static_cast<u64>(np) + static_cast<u64>(na) >
        static_cast<u64>(req->n_step_words)) { return 0ULL; }
    pos_w = pos_w + 4u + np + na;
    if (opc == 0x0003u) { depth = depth + 1u; if (depth > max_d) { max_d = depth; } }
    else if (opc == 0x0004u) {
      if (depth == 0u) { return 0ULL; }
      depth = depth - 1u; if (depth == 0u) { n_live = n_live + 1u; }
    } else if (depth == 0u) { n_live = n_live + 1u; }
  }
  if (depth != 0u || pos_w != req->n_step_words) { return 0ULL; }
  u64 lm_off = align8_up(static_cast<u64>(req->pre_aux_len));
  u64 dm_off = align8_up(lm_off + static_cast<u64>(mv) * 8ULL);
  u32 final_sw = req->n_step_words + 4u + n_live + 6u;
  u64 c_aux_off = align8_up(64ULL + static_cast<u64>(final_sw) * 4ULL);
  if (c_aux_off + dm_off + 32ULL >= out_cap) { return 0ULL; }
  u64 dm_len = ll_write_dimacs(req, out_cert + c_aux_off + dm_off,
                               out_cap - (c_aux_off + dm_off));
  if (dm_len == 0ULL) { return 0ULL; }
  u64 lr_off = align8_up(dm_off + dm_len);
  u64 aux_tot = align8_up(lr_off + g->prf_pos);
  u64 c_tot = align8_up(c_aux_off + aux_tot);
  if (c_tot > out_cap || aux_tot > 0x20000000ULL) { return 0ULL; }
  for (u64 z = 0ULL; z < c_aux_off + dm_off; z = z + 1ULL) { out_cert[z] = static_cast<u8>(0u); }
  for (u64 z = c_aux_off + dm_off + dm_len; z < c_tot; z = z + 1ULL) {
    out_cert[z] = static_cast<u8>(0u);
  }
  wr_u32_le(out_cert + 0ULL,  CPCP_MAGIC32);  wr_u32_le(out_cert + 4ULL,  CPCP_VERSION32);
  wr_u32_le(out_cert + 28ULL, n_prior + 1u);  wr_u32_le(out_cert + 32ULL, final_sw);
  wr_u32_le(out_cert + 36ULL, max_d);         wr_u32_le(out_cert + 40ULL, 65536u);
  wr_u32_le(out_cert + 44ULL, static_cast<u32>(aux_tot));
  for (u32 i = 0u; i < req->n_step_words; i = i + 1u) {
    wr_u32_le(out_cert + 64ULL + static_cast<u64>(i) * 4ULL, req->step_words[i]);
  }
  u64 ls = 64ULL + static_cast<u64>(req->n_step_words) * 4ULL;
  wr_u32_le(out_cert + ls + 0ULL, STEP_OP_SUB_LRAT);
  wr_u32_le(out_cert + ls + 4ULL, req->false_tid);
  wr_u32_le(out_cert + ls + 8ULL, n_live); wr_u32_le(out_cert + ls + 12ULL, 6u);
  u32 pw2 = 0u; u32 d2 = 0u; u32 p_out = 0u;
  for (u32 s = 0u; s < n_prior; s = s + 1u) {
    u32 opc = req->step_words[pw2] & 0xFFFFu;
    pw2 = pw2 + 4u + req->step_words[pw2 + 2u] + req->step_words[pw2 + 3u];
    if (opc == 0x0003u) { d2 = d2 + 1u; }
    else {
      if (opc == 0x0004u) { d2 = d2 - 1u; }
      if (d2 == 0u) {
        wr_u32_le(out_cert + ls + 16ULL + static_cast<u64>(p_out) * 4ULL, s); p_out = p_out + 1u;
      }
    }
  }
  u64 la = ls + 16ULL + static_cast<u64>(n_live) * 4ULL;
  wr_u32_le(out_cert + la + 0ULL, static_cast<u32>(lm_off)); wr_u32_le(out_cert + la + 4ULL, mv);
  wr_u32_le(out_cert + la + 8ULL, static_cast<u32>(dm_off));
  wr_u32_le(out_cert + la + 12ULL, static_cast<u32>(dm_len));
  wr_u32_le(out_cert + la + 16ULL, static_cast<u32>(lr_off));
  wr_u32_le(out_cert + la + 20ULL, static_cast<u32>(g->prf_pos));
  for (u32 b = 0u; b < req->pre_aux_len; b = b + 1u) { out_cert[c_aux_off + b] = req->pre_aux[b]; }
  for (u32 v = 1u; v <= mv; v = v + 1u) {
    u64 lo = c_aux_off + lm_off + static_cast<u64>(v - 1u) * 8ULL;
    wr_u32_le(out_cert + lo, v); wr_u32_le(out_cert + lo + 4ULL, req->var_to_tid[v]);
  }
  for (u64 b = 0ULL; b < g->prf_pos; b = b + 1ULL) {
    out_cert[c_aux_off + lr_off + b] = g->prf_out[b];
  }
  return c_tot;
}
extern \"C\" u64 sundance_lira_close_cpcp_lrat(C0Heap *heap, const LiraCpcpCloseReq *req,
                                               u8 *out_cert, u64 out_cap) {
  if (heap == nullptr || req == nullptr || out_cert == nullptr || req->n_clauses == 0u) {
    return 0ULL;
  }
  u64 mc64 = static_cast<u64>(req->n_clauses) + 4096ULL; u64 bl64 = 0ULL;
  for (u32 c = 0u; c < req->n_clauses; c = c + 1u) { bl64 = bl64 + req->cl_len[c]; }
  if (req->n_vars > 0x0FFFFFFFu || mc64 > 0x1FFFFFFFULL || bl64 > 0x1FFFBFFFULL) { return 0ULL; }
  u32 mv = req->n_vars; u32 max_cl = static_cast<u32>(mc64);
  u32 pool_cap = static_cast<u32>(bl64) + 16384u; u64 prf_cap = 262144ULL;
  u64 st_b = align8_up(sizeof(LiraLratSt));
  u64 v8_b = align8_up(static_cast<u64>(mv + 2u));
  u64 v4_b = align8_up(static_cast<u64>(mv + 2u) * 4ULL);
  u64 wh_b = align8_up(static_cast<u64>((mv + 2u) * 2u) * 4ULL);
  u64 mem = c0_calloc(heap, 1ULL, st_b + 4ULL * v8_b + 7ULL * v4_b + wh_b);
  if (mem == 0ULL) { return 0ULL; }
  u8 *wb = reinterpret_cast<u8 *>(mem);
  LiraLratSt *g = reinterpret_cast<LiraLratSt *>(wb);
  g->heap = heap; u64 cur = st_b;
  g->vals    = reinterpret_cast<i8 *>(wb + cur);  cur = cur + v8_b;
  g->phase   = reinterpret_cast<i8 *>(wb + cur);  cur = cur + v8_b;
  g->seen    = wb + cur;                          cur = cur + v8_b;
  g->res_d   = wb + cur;                          cur = cur + v8_b;
  g->var_lvl = reinterpret_cast<u32 *>(wb + cur); cur = cur + v4_b;
  g->var_rsn = reinterpret_cast<u32 *>(wb + cur); cur = cur + v4_b;
  g->trail   = reinterpret_cast<i32 *>(wb + cur); cur = cur + v4_b;
  g->learned = reinterpret_cast<i32 *>(wb + cur); cur = cur + v4_b;
  g->vheap   = reinterpret_cast<u32 *>(wb + cur); cur = cur + v4_b;
  g->hpos    = reinterpret_cast<u32 *>(wb + cur); cur = cur + v4_b;
  g->act     = reinterpret_cast<u32 *>(wb + cur); cur = cur + v4_b;
  g->w_head  = reinterpret_cast<u32 *>(wb + cur);
  g->cl_off    = reinterpret_cast<u32 *>(c0_calloc(heap, 1ULL, static_cast<u64>(max_cl) * 4ULL));
  g->cl_len    = reinterpret_cast<u32 *>(c0_calloc(heap, 1ULL, static_cast<u64>(max_cl) * 4ULL));
  g->unit_cids = reinterpret_cast<u32 *>(c0_calloc(heap, 1ULL, static_cast<u64>(max_cl) * 4ULL));
  g->w_next    = reinterpret_cast<u32 *>(
    c0_calloc(heap, 1ULL, (static_cast<u64>(max_cl) * 2ULL + 2ULL) * 4ULL));
  g->lit_pool  = reinterpret_cast<i32 *>(c0_calloc(heap, 1ULL, static_cast<u64>(pool_cap) * 4ULL));
  g->prf_out   = reinterpret_cast<u8 *>(c0_calloc(heap, 1ULL, prf_cap));
  g->mv = mv; g->nc = req->n_clauses; g->next_cid = req->n_clauses + 1u;
  g->max_cl = max_cl; g->pool_cap = pool_cap; g->prf_cap = prf_cap;
  g->hsz = 0u; g->act_inc = 1u; g->oom = 0u;
  if (g->cl_off == nullptr || g->cl_len == nullptr || g->unit_cids == nullptr ||
      g->w_next == nullptr || g->lit_pool == nullptr || g->prf_out == nullptr) {
    ll_free_pages(g); c0_free(heap, mem); return 0ULL;
  }
  for (u32 v = 1u; v <= mv; v = v + 1u) { g->phase[v] = static_cast<i8>(1); ll_hpush(g, v); }
  u32 empty_cid = 0u;
  for (u32 ci = 0u; ci < req->n_clauses; ci = ci + 1u) {
    u32 cid = ci + 1u; u32 rlen = req->cl_len[ci]; u32 roff = req->cl_off[ci];
    u32 poff = g->pool_len; u32 dlen = 0u;
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      i32 lk = req->cl_lits[roff + k]; bool dup = false;
      for (u32 p = 0u; p < dlen; p = p + 1u) { if (g->lit_pool[poff + p] == lk) { dup = true; } }
      if (!dup) { g->lit_pool[poff + dlen] = lk; dlen = dlen + 1u; }
    }
    g->cl_off[cid] = poff; g->cl_len[cid] = dlen; g->pool_len = poff + dlen;
    if (dlen == 0u) { if (empty_cid == 0u) { empty_cid = cid; } }
    else if (dlen == 1u) { g->unit_cids[g->n_units] = cid; g->n_units = g->n_units + 1u; }
    else {
      ll_watch_push(g, g->lit_pool[poff], cid << 1u);
      ll_watch_push(g, g->lit_pool[poff + 1u], (cid << 1u) | 1u);
    }
  }
  bool solved = (empty_cid != 0u) ? ll_analyze(g, empty_cid) : false;
  for (u32 step = 0u; step < 2000000u && !solved; step = step + 1u) {
    u32 confl = ll_bcp(g);
    if (confl != 0u) {
      bool lvl0 = (g->dec_lvl == 0u);
      if (!ll_analyze(g, confl)) { break; }
      if (lvl0) { solved = true; break; }
    } else {
      u32 pick = 0u;
      while (g->hsz > 0u) {
        u32 top = g->vheap[1u]; u32 last = g->vheap[g->hsz];
        g->hpos[top] = 0u; g->hsz = g->hsz - 1u;
        if (g->hsz > 0u) { g->vheap[1u] = last; g->hpos[last] = 1u; ll_hdown(g, 1u); }
        if (g->vals[top] == static_cast<i8>(0)) { pick = top; break; }
      }
      if (pick == 0u) { break; }
      g->dec_lvl = g->dec_lvl + 1u;
      i32 dl = (g->phase[pick] < static_cast<i8>(0))
                 ? -static_cast<i32>(pick) : static_cast<i32>(pick);
      ll_assign(g, dl, g->dec_lvl, 0u);
    }
  }
  u64 c_tot = (solved && g->prf_pos > 0ULL) ? ll_format_lrat_cert(g, req, out_cert, out_cap) : 0ULL;
  ll_free_pages(g); c0_free(heap, mem);
  return c_tot;
}
} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.FarkasEmit`. -/
def farkasEmitFns : List Fn :=
  farkas_emit_core_fns ++ farkas_cpcp_emit_fns ++ farkas_c_api_fns ++
  farkas_lia1_base_fns ++ farkas_lia1_bb_fns ++ farkas_multi_step_fns ++ farkas_lrat_close_fns

/-- Complete `P1-5` LIRA engine function list linking merged `Std.Alloc` (`27` fns) +
merged `Std.BigNum` (`44` fns) + `{LiraTableau, LraSimplex, LiraBb, FarkasEmit}` core. -/
def sundanceLiraCoreFns : List Fn :=
  Slab.c0AllocMod.fns ++ BigRat.bigNumMod.fns ++
  liraTableauFns ++ lraSimplexFns ++ liraBbFns ++ farkasEmitFns

/-- Closed acyclic `LeanQbe.T.Module` for the programmatic LIRA engine (`0` externs, `0` exits). -/
def sundanceLiraCoreMod : LeanQbe.T.Module :=
  { fns := sundanceLiraCoreFns, externs := [], exits := [] }

end

#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraCoreMod.externs.isEmpty
#guard sundanceLiraCoreMod.exits.isEmpty
#guard (farkas_lia1_base_fns ++ farkas_lia1_bb_fns ++
  farkas_multi_step_fns ++ farkas_lrat_close_fns).all (fun f => f.as.length <= 6)
#guard sundanceLiraCoreMod.fns.all (fun f =>
  !f.name.startsWith "sundance_lira_" || f.as.length <= 6)
#guard (sundanceLiraCoreFns.map Fn.name).eraseDups.length == sundanceLiraCoreFns.length

public section

theorem farkasEmitFns_wf : ∀ f ∈ farkasEmitFns, f.Wf := by
  intro f hf; simp only [farkasEmitFns, List.mem_append] at hf
  rcases hf with (((((h | h) | h) | h) | h) | h) | h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_emit_fns_wf f h
  · exact farkas_c_api_fns_wf f h
  · exact farkas_lia1_base_fns_wf f h
  · exact farkas_lia1_bb_fns_wf f h
  · exact farkas_multi_step_fns_wf f h
  · exact farkas_lrat_close_fns_wf f h

private theorem bigNumMod_wf_local : ∀ f ∈ BigRat.bigNumMod.fns, f.Wf := by
  intro f hf; simp only [BigRat.bigNumMod, BigInt.biLimbPrims, List.mem_append] at hf
  rcases hf with (h1 | h3) | h4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact LeanQbe.T.LeanLCNF.bn_trim_wf | exact LeanQbe.T.LeanLCNF.bn_copy_wf
      | exact LeanQbe.T.LeanLCNF.bn_zero_wf | exact LeanQbe.T.LeanLCNF.bn_cmp_fixed_wf
      | exact LeanQbe.T.LeanLCNF.bn_cmp_wf | exact LeanQbe.T.LeanLCNF.bn_add_wf
      | exact LeanQbe.T.LeanLCNF.bn_add_one_wf | exact LeanQbe.T.LeanLCNF.bn_sub_wf
      | exact LeanQbe.T.LeanLCNF.bn_mul_wf | exact LeanQbe.T.LeanLCNF.bn_divmod_wf
  · simp only [BigInt.biCore_fns, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact BigInt.bi_pool_init_wf | exact BigInt.bi_is_neg_wf | exact BigInt.bi_limb_len_wf
      | exact BigInt.bi_unpack_mag_wf | exact BigInt.bi_from_mag1_wf | exact BigInt.bi_pack_limbs_wf
      | exact BigInt.bi_from_i64_wf | exact BigInt.bi_cmp_pool_mag_wf | exact BigInt.bi_cmp_wf
      | exact BigInt.bi_neg_wf | exact BigInt.bi_add_core_wf | exact BigInt.bi_add_wf
      | exact BigInt.bi_sub_wf | exact BigInt.bi_mul_wf | exact BigInt.bi_divmod_wf
      | exact BigInt.bi_gcd_wf
  · simp only [BigRat.brCore_fns, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact BigRat.br_normalize_wf | exact BigRat.br_from_i64_wf
      | exact BigRat.br_from_i64_pair_wf | exact BigRat.br_add_wf | exact BigRat.br_sub_wf
      | exact BigRat.br_mul_wf | exact BigRat.br_div_wf | exact BigRat.br_cmp_wf
      | exact BigRat.br_floor_wf | exact BigRat.qd_add_wf | exact BigRat.qd_sub_wf
      | exact BigRat.qd_cmp_wf | exact BigRat.qd_mul_rat_wf | exact BigRat.qd_floor_wf

theorem sundanceLiraCoreMod_wf : ∀ f ∈ sundanceLiraCoreMod.fns, f.Wf := by
  intro f hf; simp only [sundanceLiraCoreMod, sundanceLiraCoreFns, List.mem_append] at hf
  rcases hf with ((((h | h) | h) | h) | h) | h
  · exact Slab.c0AllocMod_wf f h
  · exact bigNumMod_wf_local f h
  · exact liraTableauFns_wf f h
  · exact lraSimplexFns_wf f h
  · exact liraBbFns_wf f h
  · exact farkasEmitFns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.FarkasEmit
