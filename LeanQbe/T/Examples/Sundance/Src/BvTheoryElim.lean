/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
public import LeanQbe.T.Examples.Sundance.Src.Egraph
public import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
public import LeanQbe.T.Examples.Sundance.Src.BvLower
public import LeanQbe.T.Examples.Sundance.Src.KissatBridge
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.DriverModelEval
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.BvTheoryElim`: Certified `QF_ABV` / `QF_UFBV` / `QF_AUFBV` Reduction (`SUN-W2-3`)

Iterative, zero-recursion (`checkAcyclic == true`), `<= 6`-argument `C0++` theory reducer and
independent `"ABVM"` SAT model validator for `QF_ABV`, `QF_UFBV`, and `QF_AUFBV`:
- `sundance_bv_elim_can_route`: fail-closed fragment classifier (`Bool`, `BitVec`, closed `QF_BV`
  `Int` projections, non-nested `Array` over `Bool`/`BitVec`, and `Bool`/`BitVec` UFs).
- `bv_elim_saturate_arrays` & `bv_elim_saturate_uf`: bounded fixed-point saturation emitting
  16-byte `RulesArray` (`0x00B0..0x00B3`) and `CC01` `SUB_CC` (`0x0082`) axioms into `PROB'` +
  `CPCP`, closed by `SC_STEP_SUB_ART` (`0x0088`) on `UNSAT (20)`.
- `"ABVM"` (`0x4D564241`) model extractor and independent fail-closed validator
  `sundance_validate_abv_model` verifying functional consistency of all UF tables & array maps and
  evaluating all 47 `BitVec` operators + `Array` + `UF` assertions bottom-up on `SAT (10)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. Shared `"ABVM"` Wire ABI, Evaluator & Reduction Context Header (`sundance_bv_elim.hpp`) -/

cpp0_header! "sundance_bv_elim.hpp" "
#ifndef SUNDANCE_BV_ELIM_HPP
#define SUNDANCE_BV_ELIM_HPP

#include \"sundance_p1_3_array.hpp\"
#include \"sundance_kissat_bridge.hpp\"
#include \"sundance_model_eval.hpp\"

namespace sundance::bvelim {

static constexpr u32 ABVM_MAGIC_U32   = 0x4D564241u; // \"ABVM\" LE
static constexpr u32 ABVM_VERSION_U32 = 1u;
static constexpr u32 STEP_SUB_ART_U32 = 0x0088u;
static constexpr u64 BVELIM_DEF_FUEL  = 64000000ULL;

static constexpr u32 AVAL_UNK  = 0u;
static constexpr u32 AVAL_BOOL = 1u;
static constexpr u32 AVAL_BV   = 2u;
static constexpr u32 AVAL_ARR  = 3u;

static constexpr u32 DEDUP_ROW1   = 1u;
static constexpr u32 DEDUP_ROW2   = 2u;
static constexpr u32 DEDUP_CONST  = 3u;
static constexpr u32 DEDUP_EXT_EQ = 4u;
static constexpr u32 DEDUP_EXT_DQ = 5u;
static constexpr u32 DEDUP_CONG   = 6u;
static constexpr u32 DEDUP_ARREQ    = 7u;
static constexpr u32 DEDUP_UF_ACK   = 8u;
static constexpr u32 DEDUP_ARRITE   = 9u;
static constexpr u32 DEDUP_ARR_CONG = 10u;

struct BvElimStep {
  u32 opc;
  u32 concl_tid;
  u32 cc_off;
  u32 cc_len;
  u32 map_off;
  u32 n_cc;
};

struct BvElimDedup {
  u32 a;
  u32 b;
  u32 kind;
  u32 used;
};

_Static_assert(sizeof(BvElimStep) == 24, \"BvElimStep must be 24B\");
_Static_assert(sizeof(BvElimDedup) == 16, \"BvElimDedup must be 16B\");

struct BvElimCtx {
  ArenaBump arena;
  bv::ProbView pv;
  DagView dag;
  const u8 *orig_prob;
  u64 orig_plen;
  u32 orig_ns;
  u32 orig_nsy;
  u32 orig_nn;
  u32 orig_np;
  u32 orig_nlit;
  u32 orig_na;
  u32 orig_nlem;
  u32 orig_ndt;
  u32 *extra_conjs;
  u32 *cert_conjs;
  BvElimStep *steps;
  BvElimDedup *dedup;
  u8  *cc_aux;
  u32 n_extra;
  u32 cap_extra;
  u32 n_steps;
  u32 cap_steps;
  u32 dedup_cap;
  u32 dedup_mask;
  u32 n_cc_aux;
  u32 cap_cc_aux;
  u32 has_unprov;
  u32 approx_sat;
  u32 oom;
  u32 last_root_lit;
  u32 last_dlen;
  u64 last_dstart;
  u64 last_kcap;
  u32 scr_lits[12];
  u32 scr_map[18];
  u32 scr_eqs[16];
  u32 scr_cc[96];
  u64 wp2[2];
};

u64 abv_emit_model_from_kissat(const u8 *ext_prob, u64 ext_plen, u32 orig_nsy,
                               const u8 *bvp32_ptr, const u8 *ks_work,
                               const u64 *out_and_scratch_pair);

} // namespace sundance::bvelim

#endif
"

/-! ## 2. `QF_ABV` / `QF_UFBV` / `QF_AUFBV` Routing Classifier (`bv_elim_guard`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) bv_elim_guard "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

extern \"C\" u64 sundance_bv_elim_can_route(const u8 *prob_ptr, u64 prob_len,
                                            u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 pv_sz = bv::align8_u64(static_cast<u64>(sizeof(bv::ProbView)));
  if (work_cap <= pad + pv_sz + 16ULL) { return 0ULL; }
  bv::ProbView *pv = reinterpret_cast<bv::ProbView *>(waddr);
  if (!bv::parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  if (work_cap - pad - pv_sz < static_cast<u64>(pv->n_nodes) + 1ULL) { return 0ULL; }
  u8 *reach = reinterpret_cast<u8 *>(waddr + pv_sz);
  for (u32 i = 0u; i < pv->n_nodes; i = i + 1u) { reach[i] = 0u; }
  for (u32 a = 0u; a < pv->n_asserts; a = a + 1u) { reach[pv->get_assert(a)] = 1u; }
  u32 idx = pv->n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (reach[idx] == 0u) { continue; }
    u32 nc = pv->child_count(idx);
    for (u32 k = 0u; k < nc; k = k + 1u) { reach[pv->child_at(idx, k)] = 1u; }
  }
  bool has_th = false;
  for (u32 i = 0u; i < pv->n_nodes; i = i + 1u) {
    if (reach[i] == 0u) { continue; }
    u32 sid = pv->node_sort(i); u32 sk = pv->sort_kind(sid);
    u32 op = pv->node_op(i); u32 ar = pv->node_ar(i); u32 nc = pv->child_count(i);
    if (sk != SORT_BOOL && sk != SORT_BV && sk != SORT_INT && sk != SORT_ARRAY) { return 0ULL; }
    if (op == 0x0007u || op >= 0x00A0u ||
        (op >= 0x0091u && op <= 0x0095u && op != OP_ARRAY_DEQ_DIFF)) { return 0ULL; }
    if (op >= 0x0020u && op <= 0x003Eu && !(op >= bv::NOP_INT_LE && op <= bv::NOP_INT_GT)) {
      return 0ULL;
    }
    if (sk == SORT_ARRAY) {
      u32 isk = pv->sort_kind(pv->sort_a(sid)); u32 esk = pv->sort_kind(pv->sort_b(sid));
      if ((isk != SORT_BOOL && isk != SORT_BV) || (esk != SORT_BOOL && esk != SORT_BV)) {
        return 0ULL;
      }
      if (!((op == OP_SYM_REF && ar == AR_SYM_REF) ||
            (op == OP_ARRAY_STORE && ar == AR_POOLED && nc == 3u) ||
            (op == OP_ARRAY_CONST && ar == AR_INLINE1 && nc == 1u) ||
            (op == OP_ITE && ar == AR_POOLED && nc == 3u))) { return 0ULL; }
      has_th = true;
    }
    if (sk == SORT_INT) {
      bool ok_lit = (op == bv::NOP_INT_POS || op == bv::NOP_INT_NEG) && ar == AR_LITERAL;
      bool ok_prj = (op == bv::NOP_BVSIZE || op == bv::NOP_UBV_TO_INT ||
                     op == bv::NOP_SBV_TO_INT) &&
                    ar == AR_INLINE1 && pv->node_sort_kind(pv->node_a0(i)) == SORT_BV;
      if (!ok_lit && !ok_prj) { return 0ULL; }
    }
    if (ar == AR_SYM_REF) {
      u32 sy = pv->node_a0(i);
      if (sy >= pv->n_syms || sk == SORT_INT) { return 0ULL; }
      u32 ka = bv::read_u32_le(pv->base, pv->sym_off + static_cast<u64>(sy) * 16ULL + 4ULL);
      if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u) { return 0ULL; }
    } else if (ar == AR_SYM_APP) {
      u32 sy = pv->get_pool(pv->node_a0(i));
      if (sy >= pv->n_syms || (sk != SORT_BOOL && sk != SORT_BV)) { return 0ULL; }
      u32 ka = bv::read_u32_le(pv->base, pv->sym_off + static_cast<u64>(sy) * 16ULL + 4ULL);
      u32 sy_ar = ka >> 8;
      if ((ka & 0xFFu) != 0u || sy_ar == 0u || sy_ar > 8u || sy_ar != nc) { return 0ULL; }
      for (u32 k = 0u; k < nc; k = k + 1u) {
        u32 ask = pv->node_sort_kind(pv->child_at(i, k));
        if (ask != SORT_BOOL && ask != SORT_BV) { return 0ULL; }
      }
      has_th = true;
    }
    if ((op >= OP_ARRAY_SELECT && op <= OP_ARRAY_CONST) || op == OP_ARRAY_DEQ_DIFF) {
      has_th = true;
    }
    if (op == OP_EQ || op == OP_DISTINCT) {
      if (nc < 2u) { return 0ULL; }
      u32 csk = pv->node_sort_kind(pv->child_at(i, 0u));
      if (csk == SORT_INT && (op == OP_DISTINCT || nc != 2u)) { return 0ULL; }
      if (csk == SORT_ARRAY) {
        if (nc != 2u || ar != AR_INLINE2) { return 0ULL; }
        has_th = true;
      }
    }
  }
  return has_th ? 1ULL : 0ULL;
}

} // namespace sundance::bvelim
"

/-! ## 3. Array & UF Axiom Saturation (`bv_elim_axioms`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) bv_elim_axioms "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static bool bve_dedup_ins(BvElimCtx *ctx, u32 a, u32 b, u32 kind) {
  u64 h = fx_mix64((static_cast<u64>(a) << 32ULL) | static_cast<u64>(b));
  h = fx_mix64(h ^ static_cast<u64>(kind));
  u32 slot = static_cast<u32>(h) & ctx->dedup_mask;
  for (u32 s = 0u; s < ctx->dedup_cap; s = s + 1u) {
    BvElimDedup &cur = ctx->dedup[slot];
    if (cur.used == 0u) {
      cur.a = a; cur.b = b; cur.kind = kind; cur.used = 1u;
      return true;
    }
    if (cur.a == a && cur.b == b && cur.kind == kind) { return false; }
    slot = (slot + 1u) & ctx->dedup_mask;
  }
  ctx->oom = 1u;
  return false;
}

static void bve_push_extra_only(BvElimCtx *ctx, u32 concl) {
  if (concl == CPC_NONE_ID || ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
  ctx->has_unprov = 1u;
}

static void bve_push_arr_step(BvElimCtx *ctx, u32 opc, u32 concl) {
  if (concl == CPC_NONE_ID || ctx->n_steps >= ctx->cap_steps ||
      ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  u32 idx = ctx->n_steps;
  BvElimStep &st = ctx->steps[idx];
  st.opc = opc; st.concl_tid = concl;
  st.cc_off = 0u; st.cc_len = 0u; st.map_off = 0u; st.n_cc = 0u;
  ctx->cert_conjs[idx] = concl;
  ctx->n_steps = idx + 1u;
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
}

static void bve_push_cc_step(BvElimCtx *ctx, u32 concl, u32 n_cc, u32 n_eqs, u32 gl, u32 gr) {
  if (concl == CPC_NONE_ID || ctx->n_steps >= ctx->cap_steps ||
      ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  u32 cc_len = (6u + 4u * n_cc + 2u * n_eqs) * 4u;
  u32 cc_off = (ctx->n_cc_aux + 7u) & (~7u);
  u32 map_off = (cc_off + cc_len + 7u) & (~7u);
  u32 end_off = (map_off + n_cc * 4u + 7u) & (~7u);
  if (end_off > ctx->cap_cc_aux) { ctx->oom = 1u; return; }
  for (u32 z = ctx->n_cc_aux; z < end_off; z = z + 1u) { ctx->cc_aux[z] = 0u; }
  bv::write_u32_le(ctx->cc_aux, cc_off + 0ULL,  CC01_MAGIC);
  bv::write_u32_le(ctx->cc_aux, cc_off + 4ULL,  n_cc);
  bv::write_u32_le(ctx->cc_aux, cc_off + 8ULL,  n_eqs);
  bv::write_u32_le(ctx->cc_aux, cc_off + 12ULL, 0u);
  bv::write_u32_le(ctx->cc_aux, cc_off + 16ULL, gl);
  bv::write_u32_le(ctx->cc_aux, cc_off + 20ULL, gr);
  for (u32 u = 0u; u < 4u * n_cc; u = u + 1u) {
    bv::write_u32_le(ctx->cc_aux, cc_off + static_cast<u64>(6u + u) * 4ULL, ctx->scr_cc[u]);
  }
  for (u32 k = 0u; k < 2u * n_eqs; k = k + 1u) {
    bv::write_u32_le(ctx->cc_aux, cc_off + static_cast<u64>(6u + 4u * n_cc + k) * 4ULL,
                     ctx->scr_eqs[k]);
  }
  for (u32 u = 0u; u < n_cc; u = u + 1u) {
    bv::write_u32_le(ctx->cc_aux, map_off + static_cast<u64>(u) * 4ULL, ctx->scr_map[u]);
  }
  ctx->n_cc_aux = end_off;
  u32 idx = ctx->n_steps;
  BvElimStep &st = ctx->steps[idx];
  st.opc = STEP_SUB_CC; st.concl_tid = concl;
  st.cc_off = cc_off; st.cc_len = cc_len; st.map_off = map_off; st.n_cc = n_cc;
  ctx->cert_conjs[idx] = concl;
  ctx->n_steps = idx + 1u;
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
}

static bool bve_bv_lits_distinct(BvElimCtx const *ctx, u32 t1, u32 t2) {
  DagView const *d = &ctx->dag;
  if (t1 >= ctx->orig_nn || t2 >= ctx->orig_nn) { return false; }
  NodeRec const &n1 = d->nodes[t1]; NodeRec const &n2 = d->nodes[t2];
  if (node_op(n1) != bv::NOP_BV_LIT || node_ar(n1) != AR_LITERAL ||
      node_op(n2) != bv::NOP_BV_LIT || node_ar(n2) != AR_LITERAL ||
      n1.sort_id != n2.sort_id || n1.a1 != n2.a1) { return false; }
  for (u32 k = 0u; k < n1.a1; k = k + 1u) {
    if (ctx->pv.get_lit(n1.a0 + k) != ctx->pv.get_lit(n2.a0 + k)) { return true; }
  }
  return false;
}

static bool bve_indices_provably_neq(BvElimCtx const *ctx, u32 i, u32 j) {
  if (i == j) { return false; }
  DagView const *d = &ctx->dag;
  if (bve_bv_lits_distinct(ctx, i, j)) { return true; }
  NodeRec const &ni = d->nodes[i]; NodeRec const &nj = d->nodes[j];
  if (node_op(ni) == bv::NOP_BVADD && node_ar(ni) == AR_INLINE2 &&
      node_op(nj) == bv::NOP_BVADD && node_ar(nj) == AR_INLINE2 && ni.a0 == nj.a0) {
    if (bve_bv_lits_distinct(ctx, ni.a1, nj.a1)) { return true; }
  }
  if (node_op(ni) == bv::NOP_BVADD && node_ar(ni) == AR_INLINE2 && ni.a0 == j &&
      ni.a1 < ctx->orig_nn && node_op(d->nodes[ni.a1]) == bv::NOP_BV_LIT) {
    for (u32 k = 0u; k < d->nodes[ni.a1].a1; k = k + 1u) {
      if (ctx->pv.get_lit(d->nodes[ni.a1].a0 + k) != 0ULL) { return true; }
    }
  }
  if (node_op(nj) == bv::NOP_BVADD && node_ar(nj) == AR_INLINE2 && nj.a0 == i &&
      nj.a1 < ctx->orig_nn && node_op(d->nodes[nj.a1]) == bv::NOP_BV_LIT) {
    for (u32 k = 0u; k < d->nodes[nj.a1].a1; k = k + 1u) {
      if (ctx->pv.get_lit(d->nodes[nj.a1].a0 + k) != 0ULL) { return true; }
    }
  }
  return false;
}

static void bve_emit_arr_pair_cc(BvElimCtx *ctx, u32 a, u32 b, u32 l0, u32 l1) {
  if (l0 == CPC_NONE_ID || l1 == CPC_NONE_ID) { ctx->oom = 1u; return; }
  if (!bve_dedup_ins(ctx, l0, l1, DEDUP_ARREQ)) { return; }
  ctx->scr_map[0] = a; ctx->scr_map[1] = b;
  ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = a; ctx->scr_cc[2] = 0u; ctx->scr_cc[3] = 0u;
  ctx->scr_cc[4] = 0u; ctx->scr_cc[5] = b; ctx->scr_cc[6] = 0u; ctx->scr_cc[7] = 0u;
  ctx->scr_eqs[0] = 0u; ctx->scr_eqs[1] = 1u;
  ctx->scr_lits[0] = l0; ctx->scr_lits[1] = l1;
  bve_push_cc_step(ctx, dag_mk_or(&ctx->dag, ctx->scr_lits, 2u), 2u, 1u, 0u, 1u);
}

static void bve_emit_arr_trans_cc(BvElimCtx *ctx, u32 eq_i, u32 eq_j, u32 x, u32 mid, u32 z) {
  if (x == z || !bve_dedup_ins(ctx, eq_i, eq_j, DEDUP_ARREQ)) { return; }
  DagView *d = &ctx->dag;
  u32 u = (x < z) ? x : z; u32 v = (x < z) ? z : x;
  u32 l0 = dag_mk_node(d, OP_NOT, AR_INLINE1, eq_i, 0u, d->bool_sort);
  u32 l1 = dag_mk_node(d, OP_NOT, AR_INLINE1, eq_j, 0u, d->bool_sort);
  u32 l2 = dag_mk_eq_node(d, u, v);
  if (l0 == CPC_NONE_ID || l1 == CPC_NONE_ID || l2 == CPC_NONE_ID) { ctx->oom = 1u; return; }
  ctx->scr_map[0] = x; ctx->scr_map[1] = mid; ctx->scr_map[2] = z;
  ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = x;   ctx->scr_cc[2] = 0u;  ctx->scr_cc[3] = 0u;
  ctx->scr_cc[4] = 0u; ctx->scr_cc[5] = mid; ctx->scr_cc[6] = 0u;  ctx->scr_cc[7] = 0u;
  ctx->scr_cc[8] = 0u; ctx->scr_cc[9] = z;   ctx->scr_cc[10] = 0u; ctx->scr_cc[11] = 0u;
  ctx->scr_eqs[0] = 0u; ctx->scr_eqs[1] = 1u; ctx->scr_eqs[2] = 1u; ctx->scr_eqs[3] = 2u;
  ctx->scr_lits[0] = l0; ctx->scr_lits[1] = l1; ctx->scr_lits[2] = l2;
  bve_push_cc_step(ctx, dag_mk_or(d, ctx->scr_lits, 3u), 3u, 2u, 0u, 2u);
}

void bv_elim_saturate_arrays(BvElimCtx *ctx) {
  DagView *d = &ctx->dag;
  u32 orig_stores = 0u; bool has_arr_eq = false;
  for (u32 i = 0u; i < ctx->orig_nn; i = i + 1u) {
    u32 op = node_op(d->nodes[i]); u32 ar = node_ar(d->nodes[i]);
    if (op == OP_ARRAY_STORE) { orig_stores = orig_stores + 1u; }
    if (op == OP_ITE && arr_is_array_term(d, i)) { has_arr_eq = true; }
    if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2 &&
        arr_is_array_term(d, d->nodes[i].a0)) { has_arr_eq = true; }
  }
  if (has_arr_eq && orig_stores > 32u) { ctx->approx_sat = 1u; }
  bool conv = false;
  for (u32 round = 0u; round < 64u && ctx->oom == 0u; round = round + 1u) {
    u32 snap_nn = d->n_nodes; u32 snap_st = ctx->n_steps; u32 snap_ex = ctx->n_extra;
    for (u32 i = 0u; i < snap_nn && ctx->oom == 0u; i = i + 1u) {
      NodeRec const &nd = d->nodes[i]; u32 op = node_op(nd); u32 ar = node_ar(nd);
      if (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && arr_is_array_term(d, i) &&
          bve_dedup_ins(ctx, i, 0u, DEDUP_ARRITE)) {
        u32 c = d->pool[nd.a0]; u32 t1 = d->pool[nd.a0 + 1u]; u32 t2 = d->pool[nd.a0 + 2u];
        ctx->scr_lits[0] = dag_mk_node(d, OP_NOT, AR_INLINE1, c, 0u, d->bool_sort);
        ctx->scr_lits[1] = dag_mk_eq_node(d, i, t1);
        bve_push_extra_only(ctx, dag_mk_or(d, ctx->scr_lits, 2u));
        ctx->scr_lits[0] = c; ctx->scr_lits[1] = dag_mk_eq_node(d, i, t2);
        bve_push_extra_only(ctx, dag_mk_or(d, ctx->scr_lits, 2u));
      }
      if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2 && arr_is_array_term(d, nd.a0)) {
        u32 a = nd.a0; u32 b = nd.a1;
        if (node_op(d->nodes[a]) == OP_ARRAY_STORE && d->nodes[a].a1 == 3u &&
            dag_mk_array_select(d, a, d->pool[d->nodes[a].a0 + 1u]) == CPC_NONE_ID) {
          ctx->oom = 1u; break;
        }
        if (node_op(d->nodes[b]) == OP_ARRAY_STORE && d->nodes[b].a1 == 3u &&
            dag_mk_array_select(d, b, d->pool[d->nodes[b].a0 + 1u]) == CPC_NONE_ID) {
          ctx->oom = 1u; break;
        }
        if (op == OP_EQ && a == b) {
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ARREQ)) {
            ctx->scr_map[0] = a;
            ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = a; ctx->scr_cc[2] = 0u; ctx->scr_cc[3] = 0u;
            bve_push_cc_step(ctx, i, 1u, 0u, 0u, 0u);
          }
        } else {
          if (i < ctx->orig_nn) {
            u32 k = dag_mk_array_deq_diff(d, a, b);
            u32 sa = (k != CPC_NONE_ID) ? dag_mk_array_select(d, a, k) : CPC_NONE_ID;
            u32 sb = (k != CPC_NONE_ID) ? dag_mk_array_select(d, b, k) : CPC_NONE_ID;
            if (sa == CPC_NONE_ID || sb == CPC_NONE_ID) { ctx->oom = 1u; break; }
            if (op == OP_DISTINCT) {
              if (bve_dedup_ins(ctx, i, 0u, DEDUP_EXT_DQ)) {
                u32 n_eq = dag_mk_neq_node(d, sa, sb);
                u32 imp = (n_eq != CPC_NONE_ID)
                            ? dag_mk_node(d, OP_IMPLIES, AR_INLINE2, i, n_eq, d->bool_sort)
                            : CPC_NONE_ID;
                bve_push_arr_step(ctx, STEP_ARRAYS_EXT, imp);
              }
              if (a != b) { bve_emit_arr_pair_cc(ctx, a, b, i, dag_mk_eq_node(d, a, b)); }
            }
            if (a != b && bve_dedup_ins(ctx, a, b, DEDUP_EXT_EQ)) {
              ctx->scr_lits[0] = dag_mk_eq_node(d, a, b);
              ctx->scr_lits[1] = dag_mk_neq_node(d, sa, sb);
              bve_push_arr_step(ctx, STEP_ARRAYS_EXT, dag_mk_or(d, ctx->scr_lits, 2u));
            }
          }
          for (u32 s = 0u; op == OP_EQ && a != b && s < d->n_nodes && ctx->oom == 0u; s = s + 1u) {
            if (node_op(d->nodes[s]) != OP_ARRAY_SELECT || node_ar(d->nodes[s]) != AR_INLINE2) {
              continue;
            }
            u32 s_arr = d->nodes[s].a0; u32 s_idx = d->nodes[s].a1;
            if (s_arr == a || s_arr == b) {
              u32 sa_j = (s_arr == a) ? s : dag_mk_array_select(d, a, s_idx);
              u32 sb_j = (s_arr == b) ? s : dag_mk_array_select(d, b, s_idx);
              if (sa_j == CPC_NONE_ID || sb_j == CPC_NONE_ID) { ctx->oom = 1u; break; }
              if (bve_dedup_ins(ctx, i, s_idx, DEDUP_ARR_CONG)) {
                ctx->scr_lits[0] = dag_mk_node(d, OP_NOT, AR_INLINE1, i, 0u, d->bool_sort);
                ctx->scr_lits[1] = dag_mk_eq_node(d, sa_j, sb_j);
                bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
              }
            }
          }
        }
      }
    }
    if (has_arr_eq && orig_stores <= 32u && ctx->oom == 0u) {
      u32 mid_nn = d->n_nodes;
      for (u32 st_i = 0u; st_i < ctx->orig_nn && ctx->oom == 0u; st_i = st_i + 1u) {
        if (node_op(d->nodes[st_i]) != OP_ARRAY_STORE || d->nodes[st_i].a1 != 3u) { continue; }
        u32 spo = d->nodes[st_i].a0; u32 base = d->pool[spo]; u32 widx = d->pool[spo + 1u];
        if (dag_mk_array_select(d, st_i, widx) == CPC_NONE_ID) { ctx->oom = 1u; break; }
        for (u32 s = 0u; s < mid_nn && ctx->oom == 0u; s = s + 1u) {
          if (node_op(d->nodes[s]) == OP_ARRAY_SELECT && node_ar(d->nodes[s]) == AR_INLINE2 &&
              d->nodes[s].a0 == base && d->nodes[s].a1 != widx) {
            if (dag_mk_array_select(d, st_i, d->nodes[s].a1) == CPC_NONE_ID) {
              ctx->oom = 1u; break;
            }
          }
        }
      }
    }
    for (u32 i = 0u; i < d->n_nodes && ctx->oom == 0u; i = i + 1u) {
      if (node_op(d->nodes[i]) != OP_ARRAY_SELECT || node_ar(d->nodes[i]) != AR_INLINE2) {
        continue;
      }
      u32 arr = d->nodes[i].a0; u32 j = d->nodes[i].a1;
      u32 aop = node_op(d->nodes[arr]); u32 aar = node_ar(d->nodes[arr]);
      if (aop == OP_ARRAY_CONST && aar == AR_INLINE1) {
        if (bve_dedup_ins(ctx, i, 0u, DEDUP_CONST)) {
          bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_eq_node(d, i, d->nodes[arr].a0));
        }
      } else if (aop == OP_ARRAY_STORE && aar == AR_POOLED && d->nodes[arr].a1 == 3u) {
        u32 spo = d->nodes[arr].a0;
        u32 base = d->pool[spo]; u32 idx = d->pool[spo + 1u]; u32 val = d->pool[spo + 2u];
        if (idx == j) {
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ROW1)) {
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_eq_node(d, i, val));
          }
        } else {
          if (!bve_indices_provably_neq(ctx, idx, j) && bve_dedup_ins(ctx, i, 1u, DEDUP_ROW1)) {
            ctx->scr_lits[0] = dag_mk_neq_node(d, idx, j);
            ctx->scr_lits[1] = dag_mk_eq_node(d, i, val);
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
          }
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ROW2)) {
            u32 sr = dag_mk_array_select(d, base, j);
            if (sr == CPC_NONE_ID) { ctx->oom = 1u; break; }
            ctx->scr_lits[0] = dag_mk_eq_node(d, i, sr);
            ctx->scr_lits[1] = dag_mk_eq_node(d, idx, j);
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW, dag_mk_or(d, ctx->scr_lits, 2u));
          }
        }
      }
    }
    u32 cur_nn = d->n_nodes;
    for (u32 i = 0u; i < cur_nn && ctx->oom == 0u; i = i + 1u) {
      if (node_op(d->nodes[i]) != OP_EQ || node_ar(d->nodes[i]) != AR_INLINE2 ||
          !arr_is_array_term(d, d->nodes[i].a0) || d->nodes[i].a0 == d->nodes[i].a1) { continue; }
      u32 a0 = d->nodes[i].a0; u32 a1 = d->nodes[i].a1;
      for (u32 j = i + 1u; j < cur_nn && ctx->oom == 0u; j = j + 1u) {
        if (node_op(d->nodes[j]) != OP_EQ || node_ar(d->nodes[j]) != AR_INLINE2 ||
            !arr_is_array_term(d, d->nodes[j].a0) || d->nodes[j].a0 == d->nodes[j].a1) { continue; }
        u32 b0 = d->nodes[j].a0; u32 b1 = d->nodes[j].a1;
        if (a0 == b1 && a1 == b0) {
          bve_emit_arr_pair_cc(ctx, a0, a1,
                               dag_mk_node(d, OP_NOT, AR_INLINE1, i, 0u, d->bool_sort), j);
          bve_emit_arr_pair_cc(ctx, b0, b1,
                               dag_mk_node(d, OP_NOT, AR_INLINE1, j, 0u, d->bool_sort), i);
        } else if (a1 == b0) { bve_emit_arr_trans_cc(ctx, i, j, a0, a1, b1); }
        else if (a1 == b1) { bve_emit_arr_trans_cc(ctx, i, j, a0, a1, b0); }
        else if (a0 == b0) { bve_emit_arr_trans_cc(ctx, i, j, a1, a0, b1); }
        else if (a0 == b1) { bve_emit_arr_trans_cc(ctx, i, j, a1, a0, b0); }
      }
    }
    u32 fin_nn = d->n_nodes;
    for (u32 s1 = 0u; s1 < fin_nn && ctx->oom == 0u; s1 = s1 + 1u) {
      if (node_op(d->nodes[s1]) != OP_ARRAY_SELECT || node_ar(d->nodes[s1]) != AR_INLINE2) {
        continue;
      }
      u32 arr = d->nodes[s1].a0; u32 aop = node_op(d->nodes[arr]);
      if (aop == OP_ARRAY_STORE || aop == OP_ARRAY_CONST) { continue; }
      u32 i1 = d->nodes[s1].a1;
      for (u32 s2 = s1 + 1u; s2 < fin_nn && ctx->oom == 0u; s2 = s2 + 1u) {
        if (node_op(d->nodes[s2]) != OP_ARRAY_SELECT || node_ar(d->nodes[s2]) != AR_INLINE2 ||
            d->nodes[s2].a0 != arr) { continue; }
        u32 i2 = d->nodes[s2].a1;
        if (i1 != i2 && !bve_indices_provably_neq(ctx, i1, i2) &&
            bve_dedup_ins(ctx, s1, s2, DEDUP_CONG)) {
          ctx->scr_lits[0] = dag_mk_neq_node(d, i1, i2);
          ctx->scr_lits[1] = dag_mk_eq_node(d, s1, s2);
          bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
        }
      }
    }
    if (d->n_nodes == snap_nn && ctx->n_steps == snap_st && ctx->n_extra == snap_ex) {
      conv = true; break;
    }
  }
  if (!conv) { ctx->oom = 1u; }
}

static u32 bve_intern_cc_leaf(BvElimCtx *ctx, u32 n_cc, u32 tid) {
  for (u32 u = 0u; u < n_cc; u = u + 1u) { if (ctx->scr_map[u] == tid) { return u; } }
  ctx->scr_map[n_cc] = tid;
  ctx->scr_cc[n_cc * 4u] = 0u;     ctx->scr_cc[n_cc * 4u + 1u] = tid;
  ctx->scr_cc[n_cc * 4u + 2u] = 0u; ctx->scr_cc[n_cc * 4u + 3u] = 0u;
  return n_cc;
}

void bv_elim_saturate_uf(BvElimCtx *ctx) {
  DagView *d = &ctx->dag; u32 nn = d->n_nodes;
  for (u32 t1 = 0u; t1 < nn && ctx->oom == 0u; t1 = t1 + 1u) {
    if (node_ar(d->nodes[t1]) != AR_SYM_APP || d->nodes[t1].a1 < 2u) { continue; }
    u32 p1 = d->nodes[t1].a0; u32 ar = d->nodes[t1].a1 - 1u; u32 sy = d->pool[p1];
    for (u32 t2 = t1 + 1u; t2 < nn && ctx->oom == 0u; t2 = t2 + 1u) {
      if (node_ar(d->nodes[t2]) != AR_SYM_APP || d->nodes[t2].a1 != ar + 1u) { continue; }
      u32 p2 = d->nodes[t2].a0;
      if (d->pool[p2] != sy || ar > 8u || !bve_dedup_ins(ctx, t1, t2, DEDUP_UF_ACK)) { continue; }
      u32 n_lits = 0u; bool vac = false;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 xk = d->pool[p1 + 1u + k]; u32 yk = d->pool[p2 + 1u + k];
        if (xk == yk) { continue; }
        if (bve_indices_provably_neq(ctx, xk, yk)) { vac = true; break; }
        ctx->scr_lits[n_lits] = dag_mk_neq_node(d, xk, yk); n_lits = n_lits + 1u;
      }
      if (vac) { continue; }
      ctx->scr_lits[n_lits] = dag_mk_eq_node(d, t1, t2); n_lits = n_lits + 1u;
      u32 concl = (n_lits == 1u) ? ctx->scr_lits[0] : dag_mk_or(d, ctx->scr_lits, n_lits);
      if (ar > 2u) { bve_push_extra_only(ctx, concl); continue; }
      u32 n_cc = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 u = bve_intern_cc_leaf(ctx, n_cc, d->pool[p1 + 1u + k]);
        if (u == n_cc) { n_cc = n_cc + 1u; }
        ctx->scr_map[12u + k] = u;
      }
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 u = bve_intern_cc_leaf(ctx, n_cc, d->pool[p2 + 1u + k]);
        if (u == n_cc) { n_cc = n_cc + 1u; }
        ctx->scr_map[14u + k] = u;
      }
      u32 i10 = ctx->scr_map[12]; u32 i11 = (ar == 2u) ? ctx->scr_map[13] : 0u;
      u32 i20 = ctx->scr_map[14]; u32 i21 = (ar == 2u) ? ctx->scr_map[15] : 0u;
      u32 u1 = n_cc; ctx->scr_map[u1] = t1;
      ctx->scr_cc[u1 * 4u] = ar; ctx->scr_cc[u1 * 4u + 1u] = sy;
      ctx->scr_cc[u1 * 4u + 2u] = i10; ctx->scr_cc[u1 * 4u + 3u] = i11;
      u32 u2 = u1 + 1u; ctx->scr_map[u2] = t2;
      ctx->scr_cc[u2 * 4u] = ar; ctx->scr_cc[u2 * 4u + 1u] = sy;
      ctx->scr_cc[u2 * 4u + 2u] = i20; ctx->scr_cc[u2 * 4u + 3u] = i21;
      n_cc = u2 + 1u; u32 n_eqs = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        if (ctx->scr_map[12u + k] != ctx->scr_map[14u + k]) {
          ctx->scr_eqs[n_eqs * 2u] = ctx->scr_map[12u + k];
          ctx->scr_eqs[n_eqs * 2u + 1u] = ctx->scr_map[14u + k];
          n_eqs = n_eqs + 1u;
        }
      }
      bve_push_cc_step(ctx, concl, n_cc, n_eqs, u1, u2);
    }
  }
}

} // namespace sundance::bvelim
"

/-! ## 4. `"ABVM"` SAT Model Extractor Backed by `DriverModelEval` (`bv_elim_model_emit`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) bv_elim_model_emit "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static u32 abv_uf_find(u32 *uf, u32 x) {
  u32 r = x;
  while (uf[r] != r) { r = uf[r]; }
  while (uf[x] != r) { u32 nx = uf[x]; uf[x] = r; x = nx; }
  return r;
}

static void abv_read_ks_slot(drv::DrvEvalWs &ws, const u8 *bvp32, const u8 *ks_work,
                             u32 slot, u32 tid) {
  u32 vw = bv::read_u32_le(bvp32, 32ULL + static_cast<u64>(slot) * 8ULL + 4ULL);
  bool is_triv = (bv::read_u64_le(ks_work, 0ULL) == bv::BV_TRIVIAL_SAT_SENTINEL);
  u64 mv = is_triv ? 0ULL : bv::read_u64_le(ks_work + bv::KISSAT_M6_EXT_BYTES, 0ULL);
  const i8 *vals = is_triv ? nullptr : reinterpret_cast<const i8 *>(
      bv::read_u64_le(ks_work + bv::KISSAT_M6_EXT_BYTES, bv::KISSAT_VALUES_OFF));
  u32 cur_atom = 1u;
  for (u32 k = 0u; k < slot; k = k + 1u) {
    cur_atom = cur_atom + bv::read_u32_le(bvp32, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
  }
  u32 sid = drv::pv_node_sid(ws.pv, tid);
  if (drv::pv_sort_kind(ws.pv, sid) == SORT_BOOL) {
    u64 at = static_cast<u64>(cur_atom);
    u32 bv = (!is_triv && vals != nullptr && at < mv && vals[at << 1] > static_cast<i8>(0))
               ? 1u : 0u;
    ws.vals[tid].kind = drv::DVAL_BOOL;
    ws.vals[tid].aux = bv;
    return;
  }
  u32 nl = (vw + 63u) >> 6;
  u32 off = drv::drv_bv_alloc(ws, nl);
  if (ws.oom != 0u) { return; }
  for (u32 l = 0u; l < nl; l = l + 1u) {
    u64 limb = 0ULL; u32 bb = l << 6;
    for (u32 b = 0u; b < 64u && (bb + b) < vw; b = b + 1u) {
      u64 at = static_cast<u64>(cur_atom + bb + b);
      if (!is_triv && vals != nullptr && at < mv && vals[at << 1] > static_cast<i8>(0)) {
        limb = limb | (1ULL << b);
      }
    }
    ws.bv_pool[off + l] = limb;
  }
  ws.vals[tid].kind = drv::DVAL_BV;
  ws.vals[tid].aux = vw;
  ws.vals[tid].w0 = off;
  ws.vals[tid].w1 = nl;
}

u64 abv_emit_model_from_kissat(const u8 *ext_prob, u64 ext_plen, u32 orig_nsy,
                               const u8 *bvp32_ptr, const u8 *ks_work,
                               const u64 *out_and_scratch_pair) {
  u8 *out_ptr = reinterpret_cast<u8 *>(out_and_scratch_pair[0]);
  u64 out_cap = out_and_scratch_pair[1];
  u8 *scr_ptr = reinterpret_cast<u8 *>(out_and_scratch_pair[2]);
  u64 scr_cap = out_and_scratch_pair[3];
  if (ext_prob == nullptr || ext_plen < 64ULL || scr_cap < 4096ULL) { return 0ULL; }
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(scr_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(scr_ptr);
  u32 est_nn = bv::read_u32_le(ext_prob, 16ULL) + 1u;
  u64 b_u32 = bv::align8_u64(static_cast<u64>(est_nn) * 4ULL);
  u64 b_u8  = bv::align8_u64(static_cast<u64>(est_nn));
  u64 ws_sz = bv::align8_u64(sizeof(drv::DrvEvalWs));
  u64 aux_tot = pad + ws_sz + 5ULL * b_u32 + b_u8;
  if (scr_cap <= aux_tot + 2048ULL) { return 0ULL; }
  u8 *cur = reinterpret_cast<u8 *>(waddr);
  drv::DrvEvalWs *wp = reinterpret_cast<drv::DrvEvalWs *>(cur); cur = cur + ws_sz;
  u32 *tid_vslot = reinterpret_cast<u32 *>(cur); cur = cur + b_u32;
  u32 *arr_uf    = reinterpret_cast<u32 *>(cur); cur = cur + b_u32;
  u32 *cls_const = reinterpret_cast<u32 *>(cur); cur = cur + b_u32;
  u32 *cls_store = reinterpret_cast<u32 *>(cur); cur = cur + b_u32;
  u32 *cls_map   = reinterpret_cast<u32 *>(cur); cur = cur + b_u32;
  u8  *cls_done  = cur;                          cur = cur + b_u8;
  if (!drv::drv_init_eval_ws(*wp, ext_prob, ext_plen, drv::DRV_WS_ABVM_BIT,
                             cur, scr_cap - aux_tot)) {
    return 0ULL;
  }
  drv::DrvEvalWs &ws = *wp;
  for (u32 i = 0u; i < ws.pv.n_nodes; i = i + 1u) {
    tid_vslot[i] = CPC_NONE_ID; arr_uf[i] = i;
    cls_const[i] = CPC_NONE_ID; cls_store[i] = CPC_NONE_ID;
    cls_map[i] = CPC_NONE_ID; cls_done[i] = 0u;
  }
  u32 nv = bv::read_u32_le(bvp32_ptr, 8ULL);
  u64 bvp_bytes = (8ULL + (static_cast<u64>(nv) << 1) + bv::read_u32_le(bvp32_ptr, 16ULL) +
                   static_cast<u64>(bv::read_u32_le(bvp32_ptr, 12ULL)) * 5ULL) << 2;
  const u8 *vmap = bvp32_ptr + bv::align8_u64(bvp_bytes) + 16ULL;
  for (u32 v = 0u; v < nv; v = v + 1u) {
    u32 vt = bv::read_u32_le(vmap, static_cast<u64>(v) * 4ULL);
    if (vt < ws.pv.n_nodes) {
      tid_vslot[vt] = v; ws.reach[vt] = 1u;
      abv_read_ks_slot(ws, bvp32_ptr, ks_work, v, vt);
    }
  }
  u32 r_i = ws.pv.n_nodes;
  while (r_i > 0u) {
    r_i = r_i - 1u;
    if (ws.reach[r_i] == 0u) { continue; }
    u32 nc = drv::pv_nch(ws.pv, r_i);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = drv::pv_ch(ws.pv, r_i, k);
      if (ch < r_i) { ws.reach[ch] = 1u; }
    }
  }
  for (u32 i = 0u; i < ws.pv.n_nodes && ws.oom == 0u; i = i + 1u) {
    if (ws.reach[i] == 0u) { continue; }
    u32 oa = drv::pv_node_oa(ws.pv, i); u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
    u32 sid = drv::pv_node_sid(ws.pv, i); u32 sk = drv::pv_sort_kind(ws.pv, sid);
    if (tid_vslot[i] != CPC_NONE_ID) {
      if (op == OP_SYM_REF && ar == AR_SYM_REF) {
        drv::drv_copy_val(&ws.sym_vals[drv::pv_node_a0(ws.pv, i)], &ws.vals[i]);
      }
      continue;
    }
    if (sk == SORT_ARRAY) { continue; }
    if ((op == OP_SYM_REF && ar == AR_SYM_REF) || ar == AR_SYM_APP ||
        op == OP_ARRAY_SELECT || op == OP_ARRAY_DEQ_DIFF) {
      if (sk == SORT_BOOL) {
        ws.vals[i].kind = drv::DVAL_BOOL; ws.vals[i].aux = 0u;
      } else if (sk == SORT_BV) {
        u32 w = drv::pv_sort_a(ws.pv, sid); u32 nl = (w + 63u) >> 6;
        ws.vals[i].kind = drv::DVAL_BV; ws.vals[i].aux = w;
        ws.vals[i].w0 = drv::drv_bv_alloc(ws, nl); ws.vals[i].w1 = nl;
      }
      if (op == OP_SYM_REF && ar == AR_SYM_REF) {
        drv::drv_copy_val(&ws.sym_vals[drv::pv_node_a0(ws.pv, i)], &ws.vals[i]);
      }
      continue;
    }
    if ((op == OP_EQ || op == OP_DISTINCT) && drv::pv_nch(ws.pv, i) >= 2u &&
        drv::pv_sort_kind(ws.pv, drv::pv_node_sid(ws.pv, drv::pv_ch(ws.pv, i, 0u))) == SORT_ARRAY) {
      ws.vals[i].kind = drv::DVAL_BOOL; ws.vals[i].aux = 0u; continue;
    }
    drv::drv_eval_ground_node(ws, i);
  }
  for (u32 i = 0u; i < ws.pv.n_nodes; i = i + 1u) {
    if (ws.reach[i] == 0u) { continue; }
    u32 oa = drv::pv_node_oa(ws.pv, i); u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
    if (op == OP_EQ && ar == AR_INLINE2 &&
        drv::pv_sort_kind(ws.pv, drv::pv_node_sid(ws.pv, drv::pv_ch(ws.pv, i, 0u))) == SORT_ARRAY &&
        tid_vslot[i] != CPC_NONE_ID && ws.vals[i].aux != 0u) {
      u32 ra = abv_uf_find(arr_uf, drv::pv_node_a0(ws.pv, i));
      u32 rb = abv_uf_find(arr_uf, drv::pv_node_a1(ws.pv, i));
      if (ra != rb) { arr_uf[rb] = ra; }
    }
    if (op == OP_ITE && ar == AR_POOLED &&
        drv::pv_sort_kind(ws.pv, drv::pv_node_sid(ws.pv, i)) == SORT_ARRAY) {
      u32 br = drv::pv_ch(ws.pv, i, (ws.vals[drv::pv_ch(ws.pv, i, 0u)].aux != 0u) ? 1u : 2u);
      u32 ra = abv_uf_find(arr_uf, i); u32 rb = abv_uf_find(arr_uf, br);
      if (ra != rb) { arr_uf[rb] = ra; }
    }
  }
  for (u32 i = 0u; i < ws.pv.n_nodes; i = i + 1u) {
    if (ws.reach[i] == 0u ||
        drv::pv_sort_kind(ws.pv, drv::pv_node_sid(ws.pv, i)) != SORT_ARRAY) { continue; }
    u32 c = abv_uf_find(arr_uf, i); u32 op = drv::pv_node_oa(ws.pv, i) & 0xFFFFu;
    if (op == OP_ARRAY_CONST) { cls_const[c] = i; }
    else if (op == OP_ARRAY_STORE && cls_store[c] == CPC_NONE_ID &&
             abv_uf_find(arr_uf, drv::pv_ch(ws.pv, i, 0u)) != c) { cls_store[c] = i; }
  }
  for (u32 p = 0u; p < 16u; p = p + 1u) {
    bool chg = false;
    for (u32 i = 0u; i < ws.pv.n_nodes; i = i + 1u) {
      if (ws.reach[i] == 0u || (drv::pv_node_oa(ws.pv, i) & 0xFFFFu) != OP_ARRAY_STORE) {
        continue;
      }
      u32 cs = abv_uf_find(arr_uf, i);
      u32 cb = abv_uf_find(arr_uf, drv::pv_ch(ws.pv, i, 0u));
      if (cls_const[cs] != CPC_NONE_ID && cls_const[cb] == CPC_NONE_ID &&
          cls_store[cb] == CPC_NONE_ID) {
        cls_const[cb] = cls_const[cs]; chg = true;
      }
    }
    if (!chg) { break; }
  }
  for (u32 pass = 0u; pass <= ws.pv.n_nodes && ws.oom == 0u; pass = pass + 1u) {
    bool prog = false;
    for (u32 c = 0u; c < ws.pv.n_nodes && ws.oom == 0u; c = c + 1u) {
      u32 asid = drv::pv_node_sid(ws.pv, c);
      if (drv::pv_sort_kind(ws.pv, asid) != SORT_ARRAY || abv_uf_find(arr_uf, c) != c ||
          cls_done[c] != 0u) { continue; }
      u32 el = drv::drv_limbs_for_sort(ws.pv, drv::pv_sort_b(ws.pv, asid));
      u32 mid = CPC_NONE_ID;
      if (cls_const[c] != CPC_NONE_ID) {
        u32 cv = drv::pv_node_a0(ws.pv, cls_const[c]);
        mid = drv::drv_abvm_mk_arr(ws, asid, drv::drv_val_to_limb_off(ws, ws.vals[cv]),
                                   CPC_NONE_ID, CPC_NONE_ID, CPC_NONE_ID);
      } else if (cls_store[c] != CPC_NONE_ID && pass < ws.pv.n_nodes) {
        u32 st_t = cls_store[c];
        u32 bc = abv_uf_find(arr_uf, drv::pv_ch(ws.pv, st_t, 0u));
        if (cls_done[bc] == 0u) { continue; }
        mid = drv::drv_abvm_mk_arr(
            ws, asid, 0u, cls_map[bc],
            drv::drv_val_to_limb_off(ws, ws.vals[drv::pv_ch(ws.pv, st_t, 1u)]),
            drv::drv_val_to_limb_off(ws, ws.vals[drv::pv_ch(ws.pv, st_t, 2u)]));
      } else {
        mid = drv::drv_abvm_mk_arr(ws, asid, drv::drv_bv_alloc(ws, el), CPC_NONE_ID,
                                   CPC_NONE_ID, CPC_NONE_ID);
      }
      for (u32 s = 0u; s < ws.pv.n_nodes && ws.oom == 0u; s = s + 1u) {
        if ((drv::pv_node_oa(ws.pv, s) & 0xFFFFu) == OP_ARRAY_SELECT &&
            tid_vslot[s] != CPC_NONE_ID &&
            abv_uf_find(arr_uf, drv::pv_node_a0(ws.pv, s)) == c) {
          mid = drv::drv_abvm_mk_arr(
              ws, asid, 0u, mid,
              drv::drv_val_to_limb_off(ws, ws.vals[drv::pv_node_a1(ws.pv, s)]),
              drv::drv_val_to_limb_off(ws, ws.vals[s]));
        }
      }
      cls_map[c] = mid; cls_done[c] = 1u; prog = true;
    }
    if (!prog && pass < ws.pv.n_nodes) { pass = ws.pv.n_nodes - 1u; }
  }
  if (ws.oom != 0u || out_cap < 16ULL) { return 0ULL; }
  u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 y = 0u; y < orig_nsy; y = y + 1u) {
    u32 ka = drv::pv_sym_ka(ws.pv, y); u32 rsid = drv::pv_sym_rsid(ws.pv, y);
    u32 poff = drv::pv_sym_poff(ws.pv, y);
    u32 sy_ar = ka >> 8; u32 rsk = drv::pv_sort_kind(ws.pv, rsid);
    if ((ka & 0xFFu) != 0u) { continue; }
    if (sy_ar == 0u && rsk == SORT_BOOL) {
      if (pos + 16ULL > out_cap) { return 0ULL; }
      u32 bv = (ws.sym_vals[y].kind == drv::DVAL_BOOL) ? ws.sym_vals[y].aux : 0u;
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 0u);
      bv::write_u32_le(out_ptr, pos + 8ULL, bv); bv::write_u32_le(out_ptr, pos + 12ULL, 0u);
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    } else if (sy_ar == 0u && rsk == SORT_BV) {
      u32 w = drv::pv_sort_a(ws.pv, rsid); u32 nl = (w + 63u) >> 6;
      if (pos + 16ULL + static_cast<u64>(nl) * 8ULL > out_cap) { return 0ULL; }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 1u);
      bv::write_u32_le(out_ptr, pos + 8ULL, w); bv::write_u32_le(out_ptr, pos + 12ULL, nl);
      pos = pos + 16ULL;
      for (u32 l = 0u; l < nl; l = l + 1u) {
        u64 lv = (ws.sym_vals[y].kind == drv::DVAL_BV) ? ws.bv_pool[ws.sym_vals[y].w0 + l] : 0ULL;
        bv::write_u64_le(out_ptr, pos, lv); pos = pos + 8ULL;
      }
      n_ent = n_ent + 1u;
    } else if (sy_ar == 0u && rsk == SORT_ARRAY) {
      u32 el = drv::drv_limbs_for_sort(ws.pv, drv::pv_sort_b(ws.pv, rsid));
      u32 il = drv::drv_limbs_for_sort(ws.pv, drv::pv_sort_a(ws.pv, rsid));
      u32 mid = CPC_NONE_ID;
      for (u32 t = 0u; t < ws.pv.n_nodes; t = t + 1u) {
        if ((drv::pv_node_oa(ws.pv, t) & 0xFFFFu) == OP_SYM_REF &&
            drv::pv_node_a0(ws.pv, t) == y) {
          mid = cls_map[abv_uf_find(arr_uf, t)]; break;
        }
      }
      u32 np = (mid != CPC_NONE_ID) ? ws.abv_maps[mid].n_pairs : 0u;
      u32 pay_w = el + np * (il + el);
      if (pos + 16ULL + static_cast<u64>(pay_w) * 8ULL > out_cap) { return 0ULL; }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 3u);
      bv::write_u32_le(out_ptr, pos + 8ULL, np); bv::write_u32_le(out_ptr, pos + 12ULL, pay_w);
      pos = pos + 16ULL;
      for (u32 l = 0u; l < el; l = l + 1u) {
        u64 dv = (mid != CPC_NONE_ID) ? ws.bv_pool[ws.abv_maps[mid].def_off + l] : 0ULL;
        bv::write_u64_le(out_ptr, pos, dv); pos = pos + 8ULL;
      }
      for (u32 p = 0u; p < np; p = p + 1u) {
        u32 pio = ws.arr_pairs[(ws.abv_maps[mid].pairs_off + p) * 2u];
        u32 pvo = ws.arr_pairs[(ws.abv_maps[mid].pairs_off + p) * 2u + 1u];
        for (u32 l = 0u; l < il; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, ws.bv_pool[pio + l]); pos = pos + 8ULL;
        }
        for (u32 l = 0u; l < el; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, ws.bv_pool[pvo + l]); pos = pos + 8ULL;
        }
      }
      n_ent = n_ent + 1u;
    } else if (sy_ar > 0u && sy_ar <= 8u && (rsk == SORT_BOOL || rsk == SORT_BV)) {
      u32 row_l = drv::drv_limbs_for_sort(ws.pv, rsid);
      for (u32 k = 0u; k < sy_ar; k = k + 1u) {
        row_l = row_l + drv::drv_limbs_for_sort(ws.pv, drv::pv_pool(ws.pv, poff + k));
      }
      u32 nrows = 0u;
      for (u32 t = 0u; t < ws.pv.n_nodes; t = t + 1u) {
        if ((drv::pv_node_oa(ws.pv, t) >> 16) == AR_SYM_APP && tid_vslot[t] != CPC_NONE_ID &&
            drv::pv_pool(ws.pv, drv::pv_node_a0(ws.pv, t)) == y) {
          nrows = nrows + 1u;
        }
      }
      if (nrows > 65535u || pos + 16ULL + static_cast<u64>(nrows) * row_l * 8ULL > out_cap) {
        return 0ULL;
      }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 2u);
      bv::write_u32_le(out_ptr, pos + 8ULL, sy_ar | (nrows << 16));
      bv::write_u32_le(out_ptr, pos + 12ULL, row_l);
      pos = pos + 16ULL;
      for (u32 t = 0u; t < ws.pv.n_nodes; t = t + 1u) {
        if ((drv::pv_node_oa(ws.pv, t) >> 16) != AR_SYM_APP || tid_vslot[t] == CPC_NONE_ID ||
            drv::pv_pool(ws.pv, drv::pv_node_a0(ws.pv, t)) != y) { continue; }
        for (u32 k = 0u; k < sy_ar; k = k + 1u) {
          u32 c = drv::pv_ch(ws.pv, t, k);
          u32 al = drv::drv_limbs_for_sort(ws.pv, drv::pv_node_sid(ws.pv, c));
          u32 ao = drv::drv_val_to_limb_off(ws, ws.vals[c]);
          if (ws.oom != 0u) { return 0ULL; }
          for (u32 l = 0u; l < al; l = l + 1u) {
            bv::write_u64_le(out_ptr, pos, ws.bv_pool[ao + l]); pos = pos + 8ULL;
          }
        }
        u32 rl = drv::drv_limbs_for_sort(ws.pv, rsid);
        u32 ro = drv::drv_val_to_limb_off(ws, ws.vals[t]);
        if (ws.oom != 0u) { return 0ULL; }
        for (u32 l = 0u; l < rl; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, ws.bv_pool[ro + l]); pos = pos + 8ULL;
        }
      }
      n_ent = n_ent + 1u;
    }
  }
  if (pos > 0xFFFFFFFFULL) { return 0ULL; }
  bv::write_u32_le(out_ptr, 0ULL,  ABVM_MAGIC_U32);
  bv::write_u32_le(out_ptr, 4ULL,  ABVM_VERSION_U32);
  bv::write_u32_le(out_ptr, 8ULL,  n_ent);
  bv::write_u32_le(out_ptr, 12ULL, static_cast<u32>(pos));
  return pos;
}

} // namespace sundance::bvelim
"

/-! ## 5. `PROB'` / `CPCP` Serialization & `SCPR` Solver (`bv_elim_solve`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) bv_elim_solve "
#include \"sundance_bv_elim.hpp\"

extern \"C\" {
  bool bv_validate(const u8 *prog_ptr, u64 prog_len);
  bool bv_init_workspace(u8 *h, u8 *work_base, u64 avail, const u8 *prog_ptr);
  bool bv_eval_program(u8 *h);
  void bv_coi_mark(u8 *h, u32 root);
  bool bv_dimacs_write(u8 *h, u32 root);
  u64  kissat_solve_bytes(const u8 *cnf_ptr, u64 cnf_len, u8 *work_ptr, u64 work_cap, u64 fuel);
  u64  lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                        u8 *work_ptr, u64 work_len);
  u64  sundance_bv_lower_sub_art_ext(const u8 *prob_ptr, u64 prob_len_and_n_extra,
                                     const u32 *extra_conjs, u8 *out_ptr, u64 out_cap,
                                     const u64 *work_pair2);
  u64  sundance_validate_abv_model(const u8 *prob_ptr, u64 prob_len,
                                   const u8 *mdl_ptr, u64 mdl_len,
                                   u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {
u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap);
}

namespace sundance::bvelim {

void bv_elim_saturate_arrays(BvElimCtx *ctx);
void bv_elim_saturate_uf(BvElimCtx *ctx);

static u64 bve_dag_hash(DagView const *d, u32 a0, u32 a1, u32 op_ar, u32 sid) {
  u32 ar = op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(sid));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(a1));
    for (u32 i = 0u; i < a1; i = i + 1u) { h = fx_mix64(h ^ static_cast<u64>(d->pool[a0 + i])); }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  }
  return h;
}

static BvElimCtx *bve_init_ctx(const u8 *prob_ptr, u64 prob_len, u8 *arena_ptr, u64 arena_cap) {
  u64 csz = bv::align8_u64(sizeof(BvElimCtx));
  if (arena_cap <= csz + 16384ULL) { return nullptr; }
  BvElimCtx *ctx = reinterpret_cast<BvElimCtx *>(arena_ptr);
  for (u64 z = 0ULL; z < csz; z = z + 1ULL) { arena_ptr[z] = 0u; }
  ctx->arena.init(arena_ptr + csz, arena_cap - csz);
  if (!bv::parse_and_validate_prob(prob_ptr, prob_len, ctx->pv)) { return nullptr; }
  ctx->orig_prob = prob_ptr; ctx->orig_plen = prob_len;
  ctx->orig_ns   = ctx->pv.n_sorts;   ctx->orig_nsy  = ctx->pv.n_syms;
  ctx->orig_nn   = ctx->pv.n_nodes;   ctx->orig_np   = ctx->pv.n_pool;
  ctx->orig_nlit = ctx->pv.n_lit;     ctx->orig_na   = ctx->pv.n_asserts;
  ctx->orig_nlem = ctx->pv.n_lemmas;  ctx->orig_ndt  = ctx->pv.n_dt;
  u64 rem = (ctx->arena.cap > 16384ULL) ? (ctx->arena.cap - 16384ULL) : 0ULL;
  u64 max_n64 = rem / 256ULL;
  u32 min_n = ctx->orig_nn + 64u;
  if (max_n64 < static_cast<u64>(min_n)) { return nullptr; }
  u64 target_n = static_cast<u64>(ctx->orig_nn) * 32ULL + 8192ULL;
  u32 want_n = static_cast<u32>((target_n < max_n64) ? target_n : max_n64);
  u32 cap_p = ctx->orig_np + want_n * 4u;
  if (!dag_init(&ctx->dag, &ctx->arena, ctx->orig_ns + 4u, ctx->orig_nsy + 4u, want_n, cap_p)) {
    return nullptr;
  }
  DagView *d = &ctx->dag;
  d->n_sorts = ctx->orig_ns; d->bool_sort = CPC_NONE_ID;
  for (u32 s = 0u; s < ctx->orig_ns; s = s + 1u) {
    d->sorts[s].self = s; d->sorts[s].kind = ctx->pv.sort_kind(s);
    d->sorts[s].a = ctx->pv.sort_a(s); d->sorts[s].b = ctx->pv.sort_b(s);
    if (d->sorts[s].kind == SORT_BOOL && d->bool_sort == CPC_NONE_ID) { d->bool_sort = s; }
  }
  if (d->bool_sort == CPC_NONE_ID) { d->bool_sort = dag_add_sort(d, SORT_BOOL, 0u, 0u); }
  d->n_syms = ctx->orig_nsy;
  for (u32 y = 0u; y < ctx->orig_nsy; y = y + 1u) {
    u64 yo = ctx->pv.sym_off + static_cast<u64>(y) * 16ULL;
    d->syms[y].self = y;
    d->syms[y].kind_arity = bv::read_u32_le(prob_ptr, yo + 4ULL);
    d->syms[y].ret_sort   = bv::read_u32_le(prob_ptr, yo + 8ULL);
    d->syms[y].pool_off   = bv::read_u32_le(prob_ptr, yo + 12ULL);
  }
  d->n_pool = ctx->orig_np;
  for (u32 p = 0u; p < ctx->orig_np; p = p + 1u) { d->pool[p] = ctx->pv.get_pool(p); }
  d->n_nodes = ctx->orig_nn;
  u32 hcap = d->hc_mask + 1u;
  for (u32 i = 0u; i < ctx->orig_nn; i = i + 1u) {
    u32 a0 = ctx->pv.node_a0(i); u32 a1 = ctx->pv.node_a1(i);
    u32 oa = ctx->pv.node_op_ar(i); u32 sid = ctx->pv.node_sort(i);
    d->nodes[i].a0 = a0; d->nodes[i].a1 = a1; d->nodes[i].op_ar = oa; d->nodes[i].sort_id = sid;
    if ((oa >> 16u) != AR_LITERAL) {
      u32 sl = static_cast<u32>(bve_dag_hash(d, a0, a1, oa, sid)) & d->hc_mask;
      for (u32 st = 0u; st < hcap; st = st + 1u) {
        if (d->hc_slots[sl] == CPC_NONE_ID) { d->hc_slots[sl] = i; break; }
        sl = (sl + 1u) & d->hc_mask;
      }
    }
  }
  d->true_term  = dag_mk_node(d, OP_BOOL_TRUE,  AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  if (d->true_term == CPC_NONE_ID || d->false_term == CPC_NONE_ID) { return nullptr; }
  u32 cap_st = want_n; u32 dcap = next_pow2_u32(cap_st * 2u);
  ctx->extra_conjs = reinterpret_cast<u32 *>(ctx->arena.alloc_bytes(cap_st * 4ULL, 4ULL));
  ctx->cert_conjs  = reinterpret_cast<u32 *>(ctx->arena.alloc_bytes(cap_st * 4ULL, 4ULL));
  ctx->steps       = reinterpret_cast<BvElimStep *>(ctx->arena.alloc_bytes(cap_st * 24ULL, 8ULL));
  ctx->dedup       = reinterpret_cast<BvElimDedup *>(ctx->arena.alloc_bytes(dcap * 16ULL, 8ULL));
  if (ctx->extra_conjs == nullptr || ctx->cert_conjs == nullptr || ctx->steps == nullptr ||
      ctx->dedup == nullptr || ctx->arena.cap <= ctx->arena.used + 1024ULL) { return nullptr; }
  u64 cc_b = (ctx->arena.cap - ctx->arena.used - 64ULL) & ~7ULL;
  if (cc_b > 0x3FFFFFFFULL) { cc_b = 0x3FFFFFF8ULL; }
  ctx->cc_aux = ctx->arena.alloc_bytes(cc_b, 8ULL);
  if (ctx->cc_aux == nullptr) { return nullptr; }
  ctx->n_extra = 0u; ctx->cap_extra = cap_st;
  ctx->n_steps = 0u; ctx->cap_steps = cap_st;
  ctx->dedup_cap = dcap; ctx->dedup_mask = dcap - 1u;
  ctx->n_cc_aux = 0u; ctx->cap_cc_aux = static_cast<u32>(cc_b);
  ctx->has_unprov = 0u; ctx->oom = 0u;
  return ctx;
}

static u64 bve_serialize_prob(BvElimCtx const *ctx, u8 *dst, u64 cap) {
  DagView const *d = &ctx->dag;
  u64 p_b   = bv::align8_u64(static_cast<u64>(d->n_pool) * 4ULL);
  u64 lit_b = static_cast<u64>(ctx->orig_nlit) * 8ULL;
  u64 a_b   = bv::align8_u64(static_cast<u64>(ctx->orig_na) * 4ULL);
  u64 lem_b = bv::align8_u64(static_cast<u64>(ctx->orig_nlem) * 4ULL);
  u64 dt_b  = bv::align8_u64(static_cast<u64>(ctx->orig_ndt) * 4ULL);
  u64 tot = 64ULL + (static_cast<u64>(d->n_sorts) + static_cast<u64>(d->n_syms) +
                     static_cast<u64>(d->n_nodes)) * 16ULL + p_b + lit_b + a_b + lem_b + dt_b;
  if (tot > cap || tot > 0x7FFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  bv::write_u32_le(dst, 0ULL,  CPC_PROB_MAGIC);   bv::write_u32_le(dst, 4ULL,  CPC_WIRE_VERSION);
  bv::write_u32_le(dst, 8ULL,  d->n_sorts);       bv::write_u32_le(dst, 12ULL, d->n_syms);
  bv::write_u32_le(dst, 16ULL, d->n_nodes);       bv::write_u32_le(dst, 20ULL, d->n_pool);
  bv::write_u32_le(dst, 24ULL, ctx->orig_nlit);   bv::write_u32_le(dst, 28ULL, ctx->orig_na);
  bv::write_u32_le(dst, 32ULL, ctx->orig_nlem);   bv::write_u32_le(dst, 36ULL, ctx->orig_ndt);
  bv::write_u32_le(dst, 40ULL, static_cast<u32>(tot));
  u64 cur = 64ULL;
  for (u32 i = 0u; i < d->n_sorts; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->sorts[i].self);
    bv::write_u32_le(dst, cur + 4ULL, d->sorts[i].kind);
    bv::write_u32_le(dst, cur + 8ULL, d->sorts[i].a);
    bv::write_u32_le(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_syms; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->syms[i].self);
    bv::write_u32_le(dst, cur + 4ULL, d->syms[i].kind_arity);
    bv::write_u32_le(dst, cur + 8ULL, d->syms[i].ret_sort);
    bv::write_u32_le(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_nodes; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->nodes[i].a0);
    bv::write_u32_le(dst, cur + 4ULL, d->nodes[i].a1);
    bv::write_u32_le(dst, cur + 8ULL, d->nodes[i].op_ar);
    bv::write_u32_le(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_pool; i = i + 1u) { bv::write_u32_le(dst, cur + i * 4ULL, d->pool[i]); }
  cur = cur + p_b;
  u64 orig_tail = tot - cur;
  for (u64 b = 0ULL; b < orig_tail; b = b + 1ULL) {
    dst[cur + b] = ctx->orig_prob[ctx->pv.lit_off + b];
  }
  return tot;
}

static u64 bve_emit_cpcp_cert(BvElimCtx const *ctx, const u8 *art_aux, u64 bvp32_len,
                              u64 art_aux_len, u8 *out_ptr, u64 out_cap) {
  u32 na = ctx->orig_na; u32 nth = ctx->n_steps; u32 n_prior = na + nth;
  u32 sw = na * 5u + (4u + n_prior + 2u);
  for (u32 s = 0u; s < nth; s = s + 1u) {
    sw = sw + ((ctx->steps[s].opc == STEP_SUB_CC) ? 8u : 4u);
  }
  u64 art_end = bv::align8_u64(art_aux_len);
  u64 aux_tot = bv::align8_u64(art_end + static_cast<u64>(ctx->n_cc_aux));
  u64 aux_off = bv::align8_u64(64ULL + static_cast<u64>(sw) * 4ULL);
  u64 tot     = bv::align8_u64(aux_off + aux_tot);
  if (tot > out_cap || aux_tot > 0x7FFFFFFFULL || tot > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  bv::write_u32_le(out_ptr, 0ULL,  CPC_CERT_MAGIC);
  bv::write_u32_le(out_ptr, 4ULL,  CPC_WIRE_VERSION);
  bv::write_u32_le(out_ptr, 28ULL, n_prior + 1u);
  bv::write_u32_le(out_ptr, 32ULL, sw);
  bv::write_u32_le(out_ptr, 40ULL, 65536u);
  bv::write_u32_le(out_ptr, 44ULL, static_cast<u32>(aux_tot));
  u64 spos = 64ULL;
  for (u32 k = 0u; k < na; k = k + 1u) {
    bv::write_u32_le(out_ptr, spos + 0ULL,  STEP_ASSUME);
    bv::write_u32_le(out_ptr, spos + 4ULL,  ctx->pv.get_assert(k));
    bv::write_u32_le(out_ptr, spos + 8ULL,  0u);
    bv::write_u32_le(out_ptr, spos + 12ULL, 1u);
    bv::write_u32_le(out_ptr, spos + 16ULL, k);
    spos = spos + 20ULL;
  }
  u32 cc_base = static_cast<u32>(art_end);
  for (u32 s = 0u; s < nth; s = s + 1u) {
    BvElimStep const &st = ctx->steps[s];
    u32 s_na = (st.opc == STEP_SUB_CC) ? 4u : 0u;
    bv::write_u32_le(out_ptr, spos + 0ULL,  st.opc);
    bv::write_u32_le(out_ptr, spos + 4ULL,  st.concl_tid);
    bv::write_u32_le(out_ptr, spos + 8ULL,  0u);
    bv::write_u32_le(out_ptr, spos + 12ULL, s_na);
    spos = spos + 16ULL;
    if (s_na == 4u) {
      bv::write_u32_le(out_ptr, spos + 0ULL,  cc_base + st.cc_off);
      bv::write_u32_le(out_ptr, spos + 4ULL,  st.cc_len);
      bv::write_u32_le(out_ptr, spos + 8ULL,  cc_base + st.map_off);
      bv::write_u32_le(out_ptr, spos + 12ULL, st.n_cc);
      spos = spos + 16ULL;
    }
  }
  bv::write_u32_le(out_ptr, spos + 0ULL,  STEP_SUB_ART_U32);
  bv::write_u32_le(out_ptr, spos + 4ULL,  ctx->dag.false_term);
  bv::write_u32_le(out_ptr, spos + 8ULL,  n_prior);
  bv::write_u32_le(out_ptr, spos + 12ULL, 2u);
  spos = spos + 16ULL;
  for (u32 p = 0u; p < n_prior; p = p + 1u) {
    bv::write_u32_le(out_ptr, spos, p); spos = spos + 4ULL;
  }
  bv::write_u32_le(out_ptr, spos + 0ULL, 0u);
  bv::write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(bvp32_len));
  for (u64 b = 0ULL; b < art_aux_len; b = b + 1ULL) { out_ptr[aux_off + b] = art_aux[b]; }
  for (u64 b = art_aux_len; b < art_end; b = b + 1ULL) { out_ptr[aux_off + b] = 0u; }
  for (u64 b = 0ULL; b < static_cast<u64>(ctx->n_cc_aux); b = b + 1ULL) {
    out_ptr[aux_off + art_end + b] = ctx->cc_aux[b];
  }
  for (u64 b = aux_off + art_end + ctx->n_cc_aux; b < tot; b = b + 1ULL) { out_ptr[b] = 0u; }
  return tot;
}

static u64 bve_try_solve_bvp(BvElimCtx *ctx, const u8 *eprob, u64 eplen, bool cert_only,
                             u64 fuel_and_bvp_cap, u8 *bvp_buf) {
  u32 fuel = static_cast<u32>(fuel_and_bvp_cap >> 32);
  u64 bvp_cap = fuel_and_bvp_cap & 0xFFFFFFFFULL;
  u64 eff_fuel = (fuel == 0u) ? BVELIM_DEF_FUEL : static_cast<u64>(fuel);
  u8 *sub_work = reinterpret_cast<u8 *>(ctx->wp2[0]);
  u64 sub_wcap = ctx->wp2[1];
  u32 ne = cert_only ? ctx->n_steps : ctx->n_extra;
  const u32 *ec = cert_only ? ctx->cert_conjs : ctx->extra_conjs;
  u64 bvp32_len = sundance_bv_lower_sub_art_ext(
      eprob, eplen | (static_cast<u64>(ne) << 32), ec, bvp_buf, bvp_cap, ctx->wp2);
  if (bvp32_len == 0ULL || sub_wcap < bv::KB_BV_HDR_BYTES) { return 0ULL; }
  if (!bv_validate(bvp_buf, bvp32_len) ||
      !bv_init_workspace(sub_work, sub_work, sub_wcap, bvp_buf) ||
      !bv_eval_program(sub_work)) {
    return 0ULL;
  }
  bv::KbBvHdr *h = reinterpret_cast<bv::KbBvHdr *>(sub_work);
  u32 root_lit = reinterpret_cast<const u32 *>(h->slice_off_ptr)[h->root_node];
  ctx->last_root_lit = root_lit;
  if (root_lit == 0u) { return (bvp32_len << 8) | 20ULL; }
  if (root_lit == 1u) {
    bv::write_u64_le(sub_work, 0ULL, bv::BV_TRIVIAL_SAT_SENTINEL);
    return (bvp32_len << 8) | 10ULL;
  }
  h->marks_ptr = h->aig_ptr + (static_cast<u64>(h->aig_len) << 3);
  if (h->marks_ptr > h->work_end || static_cast<u64>(h->aig_len) > h->work_end - h->marks_ptr) {
    return 0ULL;
  }
  bv_coi_mark(sub_work, root_lit);
  if (!bv_dimacs_write(sub_work, root_lit)) { return 0ULL; }
  const u8 *dptr = reinterpret_cast<const u8 *>(h->dimacs_start);
  u64 dlen = static_cast<u64>(h->dimacs_len);
  u64 kcap = h->dimacs_start - reinterpret_cast<u64>(sub_work);
  ctx->last_dstart = h->dimacs_start;
  ctx->last_dlen   = h->dimacs_len;
  ctx->last_kcap   = kcap;
  bv::write_u64_le(sub_work, 0ULL, 0ULL);
  u64 rc = kissat_solve_bytes(dptr, dlen, sub_work, kcap, eff_fuel);
  if (rc == 10ULL || rc == 20ULL) { return (bvp32_len << 8) | rc; }
  return 0ULL;
}

extern \"C\" u64 sundance_bv_elim_solve_scpr(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                             u8 *scpr_out, u64 scpr_cap,
                                             u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || scpr_out == nullptr || work_ptr == nullptr || scpr_cap < 128ULL) {
    return 0ULL;
  }
  u64 prob_len = prob_len_and_fuel & 0xFFFFFFFFULL;
  u32 fuel     = static_cast<u32>(prob_len_and_fuel >> 32);
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 131072ULL) { return 0ULL; }
  u8 *wbase = reinterpret_cast<u8 *>(waddr);
  u64 avail = work_cap - pad;
  u32 est_nn = (prob_len >= 20ULL) ? bv::read_u32_le(prob_ptr, 16ULL) : 256u;
  u64 want_ctx = bv::align8_u64((static_cast<u64>(est_nn) * 24ULL + 4096ULL) * 256ULL);
  u64 max_ctx = bv::align8_u64(avail >> 2);
  u64 ctx_cap = (want_ctx < max_ctx) ? ((want_ctx < 65536ULL) ? 65536ULL : want_ctx) : max_ctx;
  u64 rem_work = avail - ctx_cap;
  u64 bvp_cap = bv::align8_u64(rem_work >> 3);
  if (bvp_cap < 32768ULL) { bvp_cap = bv::align8_u64(rem_work >> 2); }
  if (bvp_cap > 0x7FFFFFF8ULL) { bvp_cap = 0x7FFFFFF8ULL; }
  if (ctx_cap < 32768ULL || bvp_cap < 8192ULL || rem_work <= bvp_cap + 32768ULL) { return 0ULL; }
  u8 *bvp_buf  = wbase + ctx_cap;
  u8 *sub_work = bvp_buf + bvp_cap;
  u64 sub_wcap = rem_work - bvp_cap;

  BvElimCtx *ctx = bve_init_ctx(prob_ptr, prob_len, wbase, ctx_cap);
  if (ctx == nullptr) { return 0ULL; }
  bv_elim_saturate_arrays(ctx);
  bv_elim_saturate_uf(ctx);
  if (ctx->oom != 0u) { return 0ULL; }

  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { scpr_out[i] = 0u; }
  u64 eplen = bve_serialize_prob(ctx, scpr_out + 32ULL, scpr_cap - 32ULL);
  u64 pay_off = bv::align8_u64(32ULL + eplen);
  if (eplen == 0ULL || pay_off >= scpr_cap) { return 0ULL; }
  for (u64 z = 32ULL + eplen; z < pay_off; z = z + 1ULL) { scpr_out[z] = 0u; }
  u8 *pay = scpr_out + pay_off; u64 pay_cap = scpr_cap - pay_off;

  ctx->wp2[0] = reinterpret_cast<u64>(sub_work);
  ctx->wp2[1] = sub_wcap;
  u64 fb = bvp_cap | (static_cast<u64>(fuel) << 32);
  u64 res = bve_try_solve_bvp(ctx, scpr_out + 32ULL, eplen, false, fb, bvp_buf);
  u64 rc = res & 0xFFULL;
  u64 bvp32_len = res >> 8;

  if (rc == 10ULL) {
    u32 orig_nsy = ctx->orig_nsy;
    u32 approx_sat = ctx->approx_sat;
    u64 ks_save_cap = bv::align8_u64(sub_wcap >> 1);
    u64 *pair4 = reinterpret_cast<u64 *>(wbase);
    pair4[0] = reinterpret_cast<u64>(pay);
    pair4[1] = pay_cap;
    pair4[2] = reinterpret_cast<u64>(sub_work + ks_save_cap);
    pair4[3] = sub_wcap - ks_save_cap;
    if (bv::read_u64_le(sub_work, 0ULL) != bv::BV_TRIVIAL_SAT_SENTINEL) {
      const u8 *kh = sub_work + bv::KISSAT_M6_EXT_BYTES;
      u64 mv = bv::read_u64_le(kh, 0ULL);
      u64 val_ptr = bv::read_u64_le(kh, bv::KISSAT_VALUES_OFF);
      u64 need_end = val_ptr + (mv << 1) + 64ULL - reinterpret_cast<u64>(sub_work);
      if (val_ptr >= reinterpret_cast<u64>(sub_work) && need_end < sub_wcap) {
        u64 sc = bv::align8_u64(need_end);
        if (sc + 16384ULL <= sub_wcap) {
          pair4[2] = reinterpret_cast<u64>(sub_work + sc);
          pair4[3] = sub_wcap - sc;
        } else { return 0ULL; }
      }
    }
    u64 mlen = abv_emit_model_from_kissat(scpr_out + 32ULL, eplen, orig_nsy,
                                          bvp_buf, sub_work, pair4);
    if (mlen == 0ULL) { return 0ULL; }
    if (approx_sat != 0u &&
        sundance_validate_abv_model(prob_ptr, prob_len, pay, mlen,
                                    reinterpret_cast<u8 *>(pair4[2]), pair4[3]) != 1ULL) {
      return 0ULL;
    }
    bv::write_u32_le(scpr_out, 0ULL,  bv::SCPR_RES_MAGIC);
    bv::write_u32_le(scpr_out, 4ULL,  10u);
    bv::write_u32_le(scpr_out, 8ULL,  32u);
    bv::write_u32_le(scpr_out, 12ULL, static_cast<u32>(eplen));
    bv::write_u32_le(scpr_out, 16ULL, static_cast<u32>(pay_off));
    bv::write_u32_le(scpr_out, 20ULL, static_cast<u32>(mlen));
    bv::write_u32_le(scpr_out, 24ULL, 0u);
    bv::write_u32_le(scpr_out, 28ULL, 0u);
    return 10ULL;
  }

  if (rc == 20ULL) {
    if (ctx->has_unprov != 0u) {
      res = bve_try_solve_bvp(ctx, scpr_out + 32ULL, eplen, true, fb, bvp_buf);
      if ((res & 0xFFULL) != 20ULL) { return 0ULL; }
      bvp32_len = res >> 8;
    }
    u64 tail_off = bv::align8_u64(bvp32_len);
    u64 lrat_off = static_cast<u64>(bv::read_u32_le(bvp_buf, tail_off + 8ULL));
    u64 art_end = lrat_off;
    if (ctx->last_root_lit == 0u) {
      bv::write_u32_le(bvp_buf, tail_off + 12ULL, 0u);
    } else {
      if (lrat_off >= bvp_cap) { return 0ULL; }
      const u8 *dptr = reinterpret_cast<const u8 *>(ctx->last_dstart);
      u64 dlen = static_cast<u64>(ctx->last_dlen);
      u64 kcap = ctx->last_kcap;
      u64 lcap = bvp_cap - lrat_off;
      if (lcap > 0x7FFFFFFFULL) { lcap = 0x7FFFFFFFULL; }
      u64 lrat_len = bv::capture_binary_lrat_fueled(
          dptr, dlen, bvp_buf + lrat_off, lcap | (static_cast<u64>(fuel) << 32), sub_work, kcap);
      if (lrat_len == 0ULL) { return 0ULL; }
      art_end = bv::align8_u64(lrat_off + lrat_len);
      if (art_end > bvp_cap) { return 0ULL; }
      for (u64 z = lrat_off + lrat_len; z < art_end; z = z + 1ULL) { bvp_buf[z] = 0u; }
      bv::write_u32_le(bvp_buf, tail_off + 12ULL, static_cast<u32>(lrat_len));
    }
    u64 clen = bve_emit_cpcp_cert(ctx, bvp_buf, bvp32_len, art_end, pay, pay_cap);
    if (clen == 0ULL) { return 0ULL; }
    bv::write_u32_le(scpr_out, 0ULL,  bv::SCPR_RES_MAGIC);
    bv::write_u32_le(scpr_out, 4ULL,  20u);
    bv::write_u32_le(scpr_out, 8ULL,  32u);
    bv::write_u32_le(scpr_out, 12ULL, static_cast<u32>(eplen));
    bv::write_u32_le(scpr_out, 16ULL, static_cast<u32>(pay_off));
    bv::write_u32_le(scpr_out, 20ULL, static_cast<u32>(clen));
    bv::write_u32_le(scpr_out, 24ULL, bv::read_u32_le(pay, 28ULL));
    bv::write_u32_le(scpr_out, 28ULL, 2u);
    return 20ULL;
  }
  return 0ULL;
}

} // namespace sundance::bvelim
"

/-- Callee-first topological function list of `Sundance.Src.BvTheoryElim`. -/
def bvTheoryElimFns : List Fn :=
  bv_elim_guard_fns ++ bv_elim_axioms_fns ++ bv_elim_model_emit_fns ++ bv_elim_solve_fns

end -- @[expose] public section

#guard bvTheoryElimFns.all (fun f => f.as.length <= 6)
#guard (bvTheoryElimFns.map Fn.name).eraseDups.length == bvTheoryElimFns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function in `bvTheoryElimFns` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem bvTheoryElimFns_wf : ∀ f ∈ bvTheoryElimFns, f.Wf := by
  have h := append_wf bv_elim_guard_fns_wf bv_elim_axioms_fns_wf
  have h := append_wf h bv_elim_model_emit_fns_wf
  exact append_wf h bv_elim_solve_fns_wf

end

end LeanQbe.T.Examples.Sundance.Src
