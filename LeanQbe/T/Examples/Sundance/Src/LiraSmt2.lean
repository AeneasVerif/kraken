/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.LiraSmt2Base
public import LeanQbe.T.Examples.Sundance.Src.CdclT
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2Base
meta import LeanQbe.T.Examples.Sundance.Src.CdclT
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.LiraSmt2`: SMT-LIB2 / `CPC1` LIRA Frontend on Shared `CdclCore`

Data-pure, acyclic `C0++` (`0` recursion, `0` stack `alloca`, `<= 6` args per function):
1. Exact 63-bit `i64` fast path with seamless `Std.BigNum` (`BiPool`/`BigRat`) fallback via
   `sundance_lira_add_hyp_bignum` / `sundance_lira_get_model_bignum`; rejects legacy 2-limb
   `REAL_LIT` (`a1 == 2u`) and non-canonical literals matching `Cpc.Wire.limbsToRat?`.
2. Exact linearizations: Bool/Int/Real `ITE`, `INT_ABS`/`REAL_ABS`, `TO_INT`, `IS_INT`, and
   constant-divisor Boute Euclidean `INT_DIV`/`INT_MOD` (including `(_ divisible k)`).
3. Shared `CdclCore` 2WL + 1-UIP + EVSIDS CDCL(T) loop (`sundance_lira_solve_smt2_cfg`,
   `sundance_lira_solve_cpcp_cfg`), delegating `UF`/`USORT` combinations directly to unified
   `CdclT` (`sundance_cdclt_solve_prob_bytes`) and failing closed `UNKNOWN (0)` on unsupported
   theories/ops and uncertified non-linear models.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.LiraSmt2

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser
open LeanQbe.T.Examples.Sundance.Src.CdclCore
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_nl "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

bool ws_verify_nl_model(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  u32 n_scan = (ws->orig_nn != 0u) ? ws->orig_nn : ar->n_nodes;
  for (u32 i = 0u; i < n_scan; i = i + 1u) { ws->nl_ok[i] = static_cast<u8>(0u); }
  for (u32 tid = 0u; tid < n_scan; tid = tid + 1u) {
    if (ws->reach[tid] == static_cast<u8>(0u)) { continue; }
    NodeRec const &nd = ar->nodes[tid]; NodeOp op = node_op(nd);
    if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) {
      ws->nl_ok[tid] = static_cast<u8>((op == NodeOp::BOOL_TRUE) ? 3u : 2u);
    } else if (op == NodeOp::INT_POS || op == NodeOp::INT_NEG || op == NodeOp::REAL_LIT) {
      bool ok = (op == NodeOp::REAL_LIT) ? ws_decode_real_lit(ws, tid, &ws->nl_vals[tid])
                                         : ws_decode_int_lit(ws, tid, &ws->nl_vals[tid]);
      if (!ok) { return false; }
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::SYM_REF) {
      if (nd.sort_id == ar->sid_bool) {
        u32 bv = ws->sym_to_bvar[nd.a0];
        if (bv == WS_NONE_U32 || bv >= ws->sat.mv) { return false; }
        i8 av = ws->sat.lvals[(bv + 1u) << 1u];
        if (av == static_cast<i8>(0)) { return false; }
        ws->nl_ok[tid] = static_cast<u8>((av > static_cast<i8>(0)) ? 3u : 2u);
      } else {
        u32 lv = ws->sym_to_lvar[nd.a0];
        if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->nl_vals[tid])) { return false; }
        ws->nl_ok[tid] = static_cast<u8>(1u);
      }
    } else if (op == NodeOp::TO_REAL) {
      ws_rat_copy(&ws->nl_vals[tid], &ws->nl_vals[node_ch(ar, tid, 0u)]);
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::TO_INT) {
      if (!ws_rat_to_bigrat(ws, &ws->nl_vals[node_ch(ar, tid, 0u)], &ws->br_scr0) ||
          !ws_ensure_pool(ws, 128ULL)) { return false; }
      u64 fl = br_floor(ws->pool, &ws->br_scr0);
      if (fl == BI_OOM) { return false; }
      ws_rat_from_handles(ws, fl, BI_ONE, &ws->nl_vals[tid]);
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::IS_INT) {
      ws->nl_ok[tid] = static_cast<u8>(ws_rat_is_int(&ws->nl_vals[node_ch(ar, tid, 0u)]) ? 3u : 2u);
    } else if (op == NodeOp::INT_NEG_OP || op == NodeOp::REAL_NEG_OP) {
      if (!ws_rat_neg(ws, &ws->nl_vals[tid], &ws->nl_vals[node_ch(ar, tid, 0u)])) { return false; }
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::INT_ABS || op == NodeOp::REAL_ABS) {
      WsRat const *s = &ws->nl_vals[node_ch(ar, tid, 0u)];
      if (ws_rat_cmp(ws, s, &ws->rat_zero) < 0) {
        if (!ws_rat_neg(ws, &ws->nl_vals[tid], s)) { return false; }
      } else { ws_rat_copy(&ws->nl_vals[tid], s); }
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::INT_ADD || op == NodeOp::REAL_ADD || op == NodeOp::INT_SUB ||
               op == NodeOp::REAL_SUB || op == NodeOp::INT_MUL || op == NodeOp::REAL_MUL) {
      u32 nc = node_nch(ar, tid);
      bool sub = (op == NodeOp::INT_SUB || op == NodeOp::REAL_SUB);
      bool mul = (op == NodeOp::INT_MUL || op == NodeOp::REAL_MUL);
      if (sub && nc == 1u) {
        if (!ws_rat_neg(ws, &ws->nl_vals[tid], &ws->nl_vals[node_ch(ar, tid, 0u)])) {
          return false;
        }
      } else {
        ws_rat_copy(&ws->nl_vals[tid], &ws->nl_vals[node_ch(ar, tid, 0u)]);
        for (u32 i = 1u; i < nc; i = i + 1u) {
          WsRat const *rhs = &ws->nl_vals[node_ch(ar, tid, i)];
          bool ok = mul ? ws_rat_mul(ws, &ws->nl_vals[tid], &ws->nl_vals[tid], rhs)
                        : (sub ? ws_rat_sub(ws, &ws->nl_vals[tid], &ws->nl_vals[tid], rhs)
                               : ws_rat_add(ws, &ws->nl_vals[tid], &ws->nl_vals[tid], rhs));
          if (!ok) { return false; }
        }
      }
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::REAL_DIV) {
      WsRat const *d = &ws->nl_vals[node_ch(ar, tid, 1u)];
      if (ws_rat_is_zero(d) ||
          !ws_rat_div(ws, &ws->nl_vals[tid], &ws->nl_vals[node_ch(ar, tid, 0u)], d)) {
        return false;
      }
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::INT_DIV || op == NodeOp::INT_MOD) {
      WsRat const *a = &ws->nl_vals[node_ch(ar, tid, 0u)];
      WsRat const *b = &ws->nl_vals[node_ch(ar, tid, 1u)];
      if (!ws_rat_is_int(a) || !ws_rat_is_int(b) || ws_rat_is_zero(b) ||
          !ws_rat_to_bigrat(ws, a, &ws->br_scr0) || !ws_rat_to_bigrat(ws, b, &ws->br_scr1) ||
          !ws_ensure_pool(ws, 256ULL)) { return false; }
      ws->u_scr = BI_ZERO;
      u64 q = bi_divmod(ws->pool, ws->br_scr0.num, ws->br_scr1.num, &ws->u_scr);
      if (q == BI_OOM || ws->u_scr == BI_OOM) { return false; }
      ws_rat_from_handles(ws, (op == NodeOp::INT_DIV) ? q : ws->u_scr, BI_ONE, &ws->nl_vals[tid]);
      ws->nl_ok[tid] = static_cast<u8>(1u);
    } else if (op == NodeOp::NOT) {
      ws->nl_ok[tid] = static_cast<u8>((ws->nl_ok[node_ch(ar, tid, 0u)] == 3u) ? 2u : 3u);
    } else if (op == NodeOp::AND || op == NodeOp::OR) {
      u32 nc = node_nch(ar, tid); bool all_t = true; bool any_t = false;
      for (u32 i = 0u; i < nc; i = i + 1u) {
        if (ws->nl_ok[node_ch(ar, tid, i)] == 3u) { any_t = true; } else { all_t = false; }
      }
      ws->nl_ok[tid] = static_cast<u8>(((op == NodeOp::AND) ? all_t : any_t) ? 3u : 2u);
    } else if (op == NodeOp::IMPLIES || op == NodeOp::XOR) {
      bool a = (ws->nl_ok[node_ch(ar, tid, 0u)] == 3u);
      bool b = (ws->nl_ok[node_ch(ar, tid, 1u)] == 3u);
      ws->nl_ok[tid] = static_cast<u8>(((op == NodeOp::IMPLIES) ? (!a || b) : (a != b)) ? 3u : 2u);
    } else if (op == NodeOp::ITE) {
      u32 br = node_ch(ar, tid, (ws->nl_ok[node_ch(ar, tid, 0u)] == 3u) ? 1u : 2u);
      if (nd.sort_id == ar->sid_bool) { ws->nl_ok[tid] = ws->nl_ok[br]; }
      else {
        ws_rat_copy(&ws->nl_vals[tid], &ws->nl_vals[br]); ws->nl_ok[tid] = static_cast<u8>(1u);
      }
    } else if (op == NodeOp::EQ || op == NodeOp::DISTINCT) {
      u32 nc = node_nch(ar, tid);
      bool is_b = (ar->nodes[node_ch(ar, tid, 0u)].sort_id == ar->sid_bool);
      bool res = true;
      for (u32 i = 0u; i < nc && res; i = i + 1u) {
        u32 j_end = (op == NodeOp::EQ) ? (i + 2u <= nc ? i + 2u : i + 1u) : nc;
        for (u32 j = i + 1u; j < j_end; j = j + 1u) {
          u32 c0 = node_ch(ar, tid, i); u32 c1 = node_ch(ar, tid, j);
          bool eq = is_b ? (ws->nl_ok[c0] == ws->nl_ok[c1])
                         : (ws_rat_cmp(ws, &ws->nl_vals[c0], &ws->nl_vals[c1]) == 0);
          if ((op == NodeOp::EQ) ? !eq : eq) { res = false; break; }
        }
      }
      ws->nl_ok[tid] = static_cast<u8>(res ? 3u : 2u);
    } else {
      u32 nc = node_nch(ar, tid); bool ok_r = true;
      for (u32 i = 0u; i + 1u < nc; i = i + 1u) {
        i64 c = ws_rat_cmp(ws, &ws->nl_vals[node_ch(ar, tid, i)],
                           &ws->nl_vals[node_ch(ar, tid, i + 1u)]);
        if (c == -2) { return false; }
        bool s = (op == NodeOp::INT_LE || op == NodeOp::REAL_LE) ? (c <= 0)
               : (op == NodeOp::INT_LT || op == NodeOp::REAL_LT) ? (c < 0)
               : (op == NodeOp::INT_GE || op == NodeOp::REAL_GE) ? (c >= 0) : (c > 0);
        if (!s) { ok_r = false; break; }
      }
      ws->nl_ok[tid] = static_cast<u8>(ok_r ? 3u : 2u);
    }
    if (ws->err != 0u) { return false; }
  }
  u32 na_scan = (ws->orig_na != 0u) ? ws->orig_na : ar->n_asserts;
  for (u32 a = 0u; a < na_scan; a = a + 1u) {
    if (ws->nl_ok[ar->asserts[a]] != static_cast<u8>(3u)) { return false; }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp_conf "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

bool ws_cpcp_emit_assertions(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  u32 n_asrt = ws->orig_na;
  for (u32 a = 0u; a < n_asrt; a = a + 1u) {
    u32 root = ar->asserts[a]; ws->u32_scr[0] = a;
    if (!ws_cpcp_push_step(ws, 0x0001u, root, 1u, ws->u32_scr)) { return false; }
    u32 root_step = (ws->n_cpcp_steps > 0u) ? (ws->n_cpcp_steps - 1u) : 0u;
    if (node_op(ar->nodes[root]) == NodeOp::BOOL_FALSE && ws->saw_top_false == 0u) {
      ws->saw_top_false = 1u;
      ws->top_false_steps = ws->n_cpcp_steps; ws->top_false_words = ws->n_step_words;
    }
    i32 rlit = ws->tid_to_lit[root]; ws->unit3[0] = rlit;
    if (rlit == 0 || !ws_cpcp_add_base_cl(ws, ws->unit3, 1u)) { return false; }
    if (node_op(ar->nodes[root]) != NodeOp::AND) {
      if (!ws_add_cl1(ws, rlit)) { return false; }
      continue;
    }
    if (ws->cap_dfs_scr < 16u) {
      u64 np0 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, 16u, 4ULL);
      if (np0 == 0ULL) { return false; }
      ws->dfs_scr = reinterpret_cast<u32 *>(np0);
    }
    ws->dfs_scr[0] = root; ws->dfs_scr[1] = root_step; ws->dfs_scr[2] = 0u;
    u32 sp = 1u;
    while (sp > 0u) {
      u32 top = (sp - 1u) * 3u;
      u32 p_tid = ws->dfs_scr[top]; u32 p_step = ws->dfs_scr[top + 1u];
      u32 k = ws->dfs_scr[top + 2u]; u32 nc = node_nch(ar, p_tid);
      if (k >= nc) { sp = sp - 1u; continue; }
      ws->dfs_scr[top + 2u] = k + 1u;
      u32 ch = node_ch(ar, p_tid, k);
      if (!ws_cpcp_push_prem1_arg1(ws, 0x0040u, ch, p_step, k)) { return false; }
      u32 ch_step = (ws->n_cpcp_steps > 0u) ? (ws->n_cpcp_steps - 1u) : 0u;
      if (node_op(ar->nodes[ch]) == NodeOp::BOOL_FALSE && ws->saw_top_false == 0u) {
        ws->saw_top_false = 1u;
        ws->top_false_steps = ws->n_cpcp_steps; ws->top_false_words = ws->n_step_words;
      }
      i32 clit = ws->tid_to_lit[ch]; ws->unit3[0] = clit;
      if (clit == 0 || !ws_cpcp_add_base_cl(ws, ws->unit3, 1u)) { return false; }
      if (node_op(ar->nodes[ch]) == NodeOp::AND) {
        if (3u * (sp + 1u) > ws->cap_dfs_scr) {
          u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                                 &ws->cap_dfs_scr, 3u * (sp + 1u), 4ULL);
          if (np == 0ULL) { return false; }
          ws->dfs_scr = reinterpret_cast<u32 *>(np);
        }
        ws->dfs_scr[3u * sp] = ch; ws->dfs_scr[3u * sp + 1u] = ch_step;
        ws->dfs_scr[3u * sp + 2u] = 0u; sp = sp + 1u;
      } else if (!ws_add_cl1(ws, clit)) { return false; }
    }
  }
  return true;
}

static bool ws_cpcp_record_bb_as_lfk(SmtLiraWs *ws, const i32 *cl_lits,
                                     const u32 *base_dtids, u32 nc) {
  TermArena *ar = ws->arena;
  u32 n_fn = sundance_lira_get_bb_node(ws->ctx_h, 0u, ws->bb_info5, &ws->bb_mag_out);
  if (n_fn < 2u || n_fn > 16384u) { return false; }
  u32 need_w = 5u * n_fn + 2u * nc + 416u;
  if (!ws_ensure_aux_u32(ws, need_w)) { return false; }
  u32 *sp_pos = ws->aux_u32;          u32 *sp_neg = sp_pos + n_fn;
  u32 *sp_bv  = sp_neg + n_fn;        u32 *sp_l   = sp_bv + n_fn;
  u32 *sp_r   = sp_l + n_fn;          u32 *dfs_n  = sp_r + n_fn;
  u32 *dfs_p  = dfs_n + 66u;          u32 *pth_n  = dfs_p + 66u;
  u32 *pth_d  = pth_n + 66u;          u32 *l_dt   = pth_d + 66u;
  i32 *l_cl   = reinterpret_cast<i32 *>(l_dt + nc + 68u);
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (sundance_lira_get_bb_node(ws->ctx_h, i, ws->bb_info5, &ws->bb_mag_out) != n_fn) {
      return false;
    }
    if (ws->bb_info5[0] == 0u) {
      sp_l[i] = WS_NONE_U32; sp_r[i] = WS_NONE_U32;
    } else {
      u32 vtid = ws->bb_info5[1]; u32 lidx = ws->bb_info5[2]; u32 ridx = ws->bb_info5[3];
      u32 sgn = ws->bb_info5[4]; u64 mag = ws->bb_mag_out;
      if (vtid >= ar->n_nodes || lidx >= i || ridx >= i ||
          ar->nodes[vtid].sort_id != ar->sid_int) { return false; }
      auto kr = arena_mk_int_u64(*ar, mag, (sgn != 0u) && (mag != 0ULL));
      if (!kr.is_ok()) { return false; }
      auto lr = arena_mk_binary(*ar, NodeOp::INT_LE, vtid, kr.value_unchecked(), ar->sid_bool);
      if (!lr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return false; }
      u32 atid = lr.value_unchecked(); u32 ntid = ws_mk_not_tid(ws, atid);
      u32 bv = ws_new_bvar(ws, atid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
      if (ntid == WS_NONE_U32 || bv == WS_NONE_U32) { return false; }
      sp_pos[i] = atid; sp_neg[i] = ntid; sp_bv[i] = bv; sp_l[i] = lidx; sp_r[i] = ridx;
    }
  }
  dfs_n[0] = n_fn - 1u; dfs_p[0] = 0u;
  u32 sp = 1u; u32 depth = 0u;
  while (sp > 0u) {
    u32 idx = dfs_n[sp - 1u]; u32 ph = dfs_p[sp - 1u];
    if (sp_l[idx] == WS_NONE_U32) {
      if (depth == 0u) { return false; }
      for (u32 j = 0u; j < nc; j = j + 1u) { l_dt[j] = base_dtids[j]; l_cl[j] = cl_lits[j]; }
      for (u32 d = 0u; d < depth; d = d + 1u) {
        u32 sn = pth_n[d]; u32 sd = pth_d[d];
        l_dt[nc + d] = (sd == 0u) ? sp_neg[sn] : sp_pos[sn];
        l_cl[nc + d] = (sd == 0u) ? bv_neg_lit(sp_bv[sn]) : bv_pos_lit(sp_bv[sn]);
      }
      u32 tcl = nc + depth; u32 lconcl = WS_NONE_U32;
      if (tcl == 1u) { lconcl = l_dt[0]; }
      else if (tcl == 2u) { lconcl = ws_mk_or2_tid(ws, l_dt[0], l_dt[1]); }
      else {
        auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(l_dt, tcl), ar->sid_bool);
        if (!pr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
        lconcl = pr.value_unchecked();
      }
      if (lconcl == WS_NONE_U32) { return false; }
      u32 need_aux = ws->n_cert_aux + 65536u + tcl * 128u;
      if (need_aux > ws->cap_cert_aux) {
        u64 np = ws_cpcp_grow(ws, reinterpret_cast<u64>(ws->cert_aux),
                              &ws->cap_cert_aux, need_aux, 1ULL);
        if (np == 0ULL) { return false; }
        ws->cert_aux = reinterpret_cast<u8 *>(np);
      }
      ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
      ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 0u;
      ws->step_req.arith_sort = 1u; ws->step_req.n_prob_lits = ar->n_lits;
      u64 w = sundance_lira_emit_bb_leaf_aux(ws->ctx_h, idx, ws->cert_aux + ws->n_cert_aux,
                                             static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                             &ws->step_req, ws->step_meta6);
      if (w == 0ULL) { return false; }
      ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
      if (!ws_cpcp_push_step(ws, ws->step_meta6[0], lconcl, ws->step_meta6[1],
                             &ws->step_meta6[2]) ||
          !ws_cpcp_add_base_cl(ws, l_cl, tcl)) { return false; }
      sp = sp - 1u;
    } else if (ph == 0u) {
      if (depth >= 64u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 1u; pth_n[depth] = idx; pth_d[depth] = 0u; depth = depth + 1u;
      dfs_n[sp] = sp_l[idx]; dfs_p[sp] = 0u; sp = sp + 1u;
    } else if (ph == 1u) {
      if (depth == 0u || sp >= 64u) { return false; }
      dfs_p[sp - 1u] = 2u; pth_n[depth - 1u] = idx; pth_d[depth - 1u] = 1u;
      dfs_n[sp] = sp_r[idx]; dfs_p[sp] = 0u; sp = sp + 1u;
    } else {
      depth = depth - 1u; sp = sp - 1u;
    }
  }
  return true;
}

bool ws_cpcp_record_theory_conflict(SmtLiraWs *ws, const i32 *cl_lits, u32 nc) {
  TermArena *ar = ws->arena;
  u32 n_mags = sundance_lira_get_bb_split_mags(ws->ctx_h, nullptr, 0u);
  if (n_mags == WS_NONE_U32 || n_mags > 16384u) { return false; }
  if (n_mags > 0u) {
    if (n_mags > ws->cap_limb_scr) {
      u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr),
                             &ws->cap_limb_scr, n_mags, 8ULL);
      if (np == 0ULL) { return false; }
      ws->limb_scr = reinterpret_cast<u64 *>(np);
    }
    sundance_lira_get_bb_split_mags(ws->ctx_h, ws->limb_scr, n_mags);
    for (u32 i = 0u; i < n_mags; i = i + 1u) {
      u64 m = ws->limb_scr[i]; bool found = false;
      for (u32 j = 0u; j < ar->n_lits; j = j + 1u) {
        if (ar->lits[j] == m) { found = true; break; }
      }
      if (!found) {
        u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ar->lits),
                               &ar->cap_lits, ar->n_lits + 1u, 8ULL);
        if (np == 0ULL) { return false; }
        ar->lits = reinterpret_cast<u64 *>(np); ar->lits[ar->n_lits] = m; ar->n_lits += 1u;
      }
    }
  }
  u32 concl = WS_NONE_U32; u32 asort = 2u;
  if (!ws_ensure_conf_scr(ws, 2u * nc + 8u)) { return false; }
  u32 *dtids = reinterpret_cast<u32 *>(ws->conf_scr);
  if (nc == 0u) {
    auto fr = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
    if (!fr.is_ok()) { return false; }
    concl = fr.value_unchecked();
  } else {
    for (u32 i = 0u; i < nc; i = i + 1u) {
      i32 l = cl_lits[i]; u32 atid = ws->bvars[lit_to_bv(l)].tid;
      if (atid == WS_NONE_U32 || node_nch(ar, atid) != 2u) { return false; }
      u32 cur_s = (ar->nodes[node_ch(ar, atid, 0u)].sort_id == ar->sid_real) ? 1u : 0u;
      if (asort == 2u) { asort = cur_s; } else if (asort != cur_s) { asort = 1u; }
      dtids[i] = (l > 0) ? atid : ws_mk_not_tid(ws, atid);
      if (dtids[i] == WS_NONE_U32) { return false; }
    }
    if (nc == 1u) { concl = dtids[0]; }
    else if (nc == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
    else {
      auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, nc), ar->sid_bool);
      if (!pr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
      concl = pr.value_unchecked();
    }
  }
  if (concl == WS_NONE_U32) { return false; }
  u32 n_fn = sundance_lira_get_bb_node(ws->ctx_h, 0u, ws->bb_info5, &ws->bb_mag_out);
  u32 need_aux = ws->n_cert_aux + 131072u + nc * 128u + n_fn * 256u;
  if (need_aux > ws->cap_cert_aux) {
    u64 np = ws_cpcp_grow(ws, reinterpret_cast<u64>(ws->cert_aux),
                          &ws->cap_cert_aux, need_aux, 1ULL);
    if (np == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(np);
  }
  ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
  ws->step_req.aux_base_off = ws->n_cert_aux;
  ws->step_req.allow_ord1 =
    (ar->logic_id == static_cast<u32>(LogicId::QF_RDL) && nc <= 8u) ? 1u : 0u;
  ws->step_req.arith_sort = asort; ws->step_req.n_prob_lits = ar->n_lits;
  u64 w = sundance_lira_emit_step_aux(ws->ctx_h, ws->cert_aux + ws->n_cert_aux,
                                      static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                      &ws->step_req, ws->step_meta6);
  if (w == 0ULL) {
    return ws_cpcp_record_bb_as_lfk(ws, cl_lits, dtids, nc);
  }
  ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
  if (!ws_cpcp_push_step(ws, ws->step_meta6[0], concl, ws->step_meta6[1], &ws->step_meta6[2])) {
    return false;
  }
  if (nc == 0u && ws->saw_top_false == 0u) {
    ws->saw_top_false = 1u;
    ws->top_false_steps = ws->n_cpcp_steps; ws->top_false_words = ws->n_step_words;
  }
  return (nc == 0u) ? true : ws_cpcp_add_base_cl(ws, cl_lits, nc);
}

bool ws_cpcp_check_neq_model(SmtLiraWs *ws) {
  TermArena *ar = ws->arena; u32 added = 0u;
  for (u32 i = 0u; i < ws->n_eq_pairs && added < 4u; i = i + 1u) {
    if (ws->eq_pairs[i].pad != 0u) { continue; }
    u32 bv = ws->eq_pairs[i].bv;
    if (bv >= ws->sat.mv || ws->sat.lvals[(bv + 1u) << 1u] >= static_cast<i8>(0)) { continue; }
    u32 eq_tid = ws->bvars[bv].tid;
    if (eq_tid == WS_NONE_U32 || node_nch(ar, eq_tid) != 2u) { ws->err = 1u; return true; }
    u32 u = node_ch(ar, eq_tid, 0u); u32 v = node_ch(ar, eq_tid, 1u);
    if (u >= ws->cap_tid_map || v >= ws->cap_tid_map) { ws->err = 1u; return true; }
    if (!ws_eval_aff_model(ws, u, &ws->r_scr[0]) || !ws_eval_aff_model(ws, v, &ws->r_scr[1])) {
      return added > 0u;
    }
    if (ws_rat_cmp(ws, &ws->r_scr[0], &ws->r_scr[1]) != 0) { continue; }
    NodeOp lt_op = (ar->nodes[u].sort_id == ar->sid_real) ? NodeOp::REAL_LT : NodeOp::INT_LT;
    auto lr = arena_mk_binary(*ar, lt_op, u, v, ar->sid_bool);
    auto gr = arena_mk_binary(*ar, lt_op, v, u, ar->sid_bool);
    if (!lr.is_ok() || !gr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) {
      ws->err = 1u; return true;
    }
    u32 lt_tid = lr.value_unchecked(); u32 gt_tid = gr.value_unchecked();
    u32 blt = ws_mk_cmp_bvar(ws, lt_tid, u, v, true);
    u32 bgt = ws_mk_cmp_bvar(ws, gt_tid, v, u, true);
    if (blt == WS_NONE_U32 || bgt == WS_NONE_U32) {
      ws->err = 1u; return true;
    }
    i32 leq = bv_pos_lit(bv); i32 llt = bv_pos_lit(blt); i32 lgt = bv_pos_lit(bgt);
    ws->unit3[0] = leq; ws->unit3[1] = llt; ws->unit3[2] = lgt;
    if (!ws_add_clause(ws, ws->unit3, 3u)) { ws->err = 1u; return true; }
    ws->unit3[0] = -leq; ws->unit3[1] = -llt;
    if (!ws_cpcp_emit_eq_lt_excl_lfk(ws, eq_tid, lt_tid, u, v, 0u)) {
      ws->err = 1u; return true;
    }
    ws->unit3[0] = -leq; ws->unit3[1] = -lgt;
    if (!ws_cpcp_emit_eq_lt_excl_lfk(ws, eq_tid, gt_tid, u, v, 1u)) {
      ws->err = 1u; return true;
    }
    ws->eq_pairs[i].pad = 1u; added = added + 1u;
  }
  return added > 0u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_core_glue "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

static bool ws_sync_sat_vars(SmtLiraWs *ws) {
  ::sundance::cdcl::CdclCoreCtx &g = ws->sat;
  if (ws->n_bvars > g.cap_mv) {
    u32 nc = (g.cap_mv < 64u) ? 64u : g.cap_mv;
    while (nc < ws->n_bvars) { nc = nc * 2u; }
    if (!::sundance::cdcl::cdcl_core_grow_vars(&g, nc, nullptr, nullptr) &&
        !::sundance::cdcl::cdcl_core_grow_vars(&g, ws->n_bvars + 16u, nullptr, nullptr)) {
      ws->err = 1u; return false;
    }
  }
  while (g.mv < ws->n_bvars) {
    u32 bv = g.mv; u32 v = bv + 1u;
    bool is_g = (ws->bvars[bv].kind == BV_GUARD);
    ::sundance::cdcl::cdcl_core_register_var(
        g, v, is_g ? static_cast<i8>(-1) : static_cast<i8>(1));
    if (!is_g) { ::sundance::cdcl::cdcl_core_bump_var(g, v); }
  }
  return true;
}

static inline void ws_sync_lira_bt(SmtLiraWs *ws) {
  if (ws->sat.dec_lvl < ws->lira_lvl) {
    sundance_lira_backtrack(ws->ctx_h, ws->sat.dec_lvl);
    ws->lira_lvl = ws->sat.dec_lvl;
    ws->t_dirty = 1u;
  }
  if (ws->lira_qhead > ws->sat.trail_len) { ws->lira_qhead = ws->sat.trail_len; }
}

static u32 ws_handle_theory_unsat(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  u32 need_c = (ws->n_bvars > 1024u) ? (ws->n_bvars + 16u) : 1024u;
  if (!ws_ensure_conf_scr(ws, need_c)) { return 2u; }
  u32 nc = sundance_lira_extract_conflict_lits(ws->ctx_h, ws->conf_scr, ws->cap_conf_scr);
  if (nc == 0u && ws->sat.dec_lvl != 0u) { return 2u; }
  if (nc > ws->cap_dfs_scr) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                           &ws->cap_dfs_scr, nc + 1u, 4ULL);
    if (np == 0ULL) { return 2u; }
    ws->dfs_scr = reinterpret_cast<u32 *>(np);
  }
  i32 *copy = reinterpret_cast<i32 *>(ws->dfs_scr);
  u32 max_lvl = 0u;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    copy[i] = ws->conf_scr[i];
    u32 v = ::sundance::cdcl::cdcl_abs_i32(copy[i]);
    if (v <= ws->sat.mv) {
      if (ws->sat.var_lvl[v] > max_lvl) { max_lvl = ws->sat.var_lvl[v]; }
      if (ws->bvars[v - 1u].kind != BV_GUARD) {
        ::sundance::cdcl::cdcl_core_bump_var_half(ws->sat, v);
      }
    }
  }
  ::sundance::cdcl::cdcl_core_decay_scores(ws->sat);
  ws->sat_confls = ws->sat_confls + 1u;
  if (ws->cpcp_mode == 1u && !ws_cpcp_record_theory_conflict(ws, copy, nc)) {
    ws->cpcp_unprovable = 1u; ws->cpcp_mode = 2u;
  }
  if (ws->cpcp_mode == 0u && out_buf != nullptr && out_cap >= 24ULL) {
    sundance_lira_emit_witness(ws->ctx_h, out_buf, out_cap, 1u);
  }
  if (nc == 0u || max_lvl == 0u || ws->sat.dec_lvl == 0u) {
    if (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u) { return 2u; }
    return 1u;
  }
  return ws_add_clause(ws, copy, nc) ? 0u : 2u;
}

static u64 ws_solve_loop(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  ::sundance::cdcl::CdclCoreCtx &g = ws->sat;
  ws->lira_lvl = 0u; ws->lira_qhead = 0u; ws->sat_confls = 0u;
  u32 rst_idx = 0u, next_rst = 100u;
  ws->t_dirty = 1u;
  for (u32 loops = 0u; loops < ws->cfg.max_loops; loops = loops + 1u) {
    if (ws->err != 0u || !ws_sync_sat_vars(ws)) { return LIRA_UNKNOWN; }
    if (g.unsat != 0u) {
      return (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u)
               ? LIRA_UNKNOWN : LIRA_UNSAT;
    }
    if (g.w_pool_top + g.w_guard >= g.w_pool_cap &&
        !::sundance::cdcl::cdcl_core_rebuild_watches(g)) {
      return LIRA_UNKNOWN;
    }
    if (ws->n_cl_lits > 0u) {
      u32 wp = ws->n_cl_lits; ws->n_cl_lits = 0u;
      if (!::sundance::cdcl::cdcl_core_prepare_ext_batch(g, ws->cl_lits, 0u, wp)) {
        return LIRA_UNKNOWN;
      }
      ws_sync_lira_bt(ws);
      if (g.unsat != 0u) {
        return (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u)
                 ? LIRA_UNKNOWN : LIRA_UNSAT;
      }
      u32 econf = ::sundance::cdcl::cdcl_core_commit_ext_batch(g);
      if (g.oom != 0u) { return LIRA_UNKNOWN; }
      ws_sync_lira_bt(ws);
      if (g.unsat != 0u) {
        return (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u)
                 ? LIRA_UNKNOWN : LIRA_UNSAT;
      }
      if (econf != 0u) {
        ws->sat_confls += 1u;
        if (!::sundance::cdcl::cdcl_core_analyze_uip(g, econf)) {
          return (g.oom != 0u || ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u ||
                  ws->err != 0u) ? LIRA_UNKNOWN : LIRA_UNSAT;
        }
        ws_sync_lira_bt(ws);
        ::sundance::cdcl::cdcl_core_commit_uip(g);
        continue;
      }
    }
    u32 pconf = ::sundance::cdcl::cdcl_core_bcp(g);
    if (g.oom != 0u) { return LIRA_UNKNOWN; }
    if (pconf != 0u) {
      ws->sat_confls += 1u;
      if (!::sundance::cdcl::cdcl_core_analyze_uip(g, pconf)) {
        return (g.oom != 0u || ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u ||
                ws->err != 0u) ? LIRA_UNKNOWN : LIRA_UNSAT;
      }
      ws_sync_lira_bt(ws);
      ::sundance::cdcl::cdcl_core_commit_uip(g);
      continue;
    }
    u32 th_conf = 0u;
    while (ws->lira_qhead < g.trail_len) {
      i32 lit = ::sundance::cdcl::cdcl_to_i32(g.trail[ws->lira_qhead]);
      ws->lira_qhead = ws->lira_qhead + 1u;
      BVarInfo const &b = ws->bvars[lit_to_bv(lit)];
      u32 hid = (lit > 0) ? b.pos_hyp : b.neg_hyp;
      if (hid != WS_NONE_U32) {
        ws->t_dirty = 1u;
        if (sundance_lira_assert_hyp(ws->ctx_h, hid) == 0u) { th_conf = 1u; break; }
      }
    }
    if (th_conf != 0u) {
      if (sundance_lira_check_lira(ws->ctx_h) != LIRA_UNSAT) { return LIRA_UNKNOWN; }
      u32 tr = ws_handle_theory_unsat(ws, out_buf, out_cap);
      if (tr == 1u) { return LIRA_UNSAT; }
      if (tr == 2u) { return LIRA_UNKNOWN; }
      continue;
    }
    if (ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc = sundance_lira_check_lra(ws->ctx_h);
      if (rc == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
      if (rc == LIRA_UNSAT) {
        if (sundance_lira_check_lira(ws->ctx_h) != LIRA_UNSAT) { return LIRA_UNKNOWN; }
        u32 tr = ws_handle_theory_unsat(ws, out_buf, out_cap);
        if (tr == 1u) { return LIRA_UNSAT; }
        if (tr == 2u) { return LIRA_UNKNOWN; }
        continue;
      }
    }
    if (g.dec_lvl > 0u && ws->sat_confls >= next_rst) {
      rst_idx += 1u;
      next_rst = ws->sat_confls + 100u * ::sundance::cdcl::cdcl_core_luby(rst_idx);
      ::sundance::cdcl::cdcl_core_backtrack_to(g, 0u);
      ws_sync_lira_bt(ws);
      if (ws->sat_dyn_used * 2ULL >= g.dyn_cap && ws->sat_confls >= g.reduce_lim) {
        if (!::sundance::cdcl::cdcl_core_reduce_db(g, 0u, ws->sat_confls)) { return LIRA_UNKNOWN; }
      }
      continue;
    }
    u32 best_v = ::sundance::cdcl::cdcl_core_pick_decision(g);
    if (best_v != 0u) {
      if (sundance_lira_push(ws->ctx_h) == 0u) { return LIRA_UNKNOWN; }
      g.dec_lvl = g.dec_lvl + 1u; ws->lira_lvl = g.dec_lvl;
      i32 bv = static_cast<i32>(best_v);
      i32 dec = (ws->bvars[best_v - 1u].kind == BV_GUARD || g.phase[best_v] < static_cast<i8>(0))
                  ? -bv : bv;
      g.assign_lit(::sundance::cdcl::cdcl_from_i32(dec), g.dec_lvl, 0u);
      continue;
    }
    u64 lrc = sundance_lira_check_lira(ws->ctx_h);
    if (lrc == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
    if (lrc == LIRA_UNSAT) {
      u32 tr = ws_handle_theory_unsat(ws, out_buf, out_cap);
      if (tr == 1u) { return LIRA_UNSAT; }
      if (tr == 2u) { return LIRA_UNKNOWN; }
      continue;
    }
    if (ws->cpcp_mode != 0u && ws_cpcp_check_neq_model(ws)) {
      if (ws->err != 0u) { return LIRA_UNKNOWN; }
      continue;
    }
    if (ws->has_nl != 0u) {
      if (ws_verify_nl_model(ws)) { return LIRA_SAT; }
      ws->nl_incomplete = 1u;
      if (g.dec_lvl == 0u) { return LIRA_UNKNOWN; }
      u32 dl_cnt = 0u;
      for (u32 i = 0u; i < g.trail_len; i = i + 1u) {
        u32 ul = g.trail[i]; u32 v = ul >> 1u;
        if (g.var_rsn[v] == 0u && g.var_lvl[v] > 0u) {
          if (!ws_ensure_conf_scr(ws, dl_cnt + 1u)) { return LIRA_UNKNOWN; }
          ws->conf_scr[dl_cnt] = -::sundance::cdcl::cdcl_to_i32(ul);
          dl_cnt = dl_cnt + 1u;
        }
      }
      if (dl_cnt == 0u || !ws_add_clause(ws, ws->conf_scr, dl_cnt)) { return LIRA_UNKNOWN; }
      continue;
    }
    return LIRA_SAT;
  }
  return LIRA_UNKNOWN;
}

u64 ws_solve(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  u32 init_mv = (ws->n_bvars < 32u) ? 32u : (ws->n_bvars + 32u);
  u32 init_cl = (ws->n_clauses < 64u) ? 64u : (ws->n_clauses + 128u);
  u64 sat_base = 0ULL; u64 sat_bytes = 0ULL; bool own_pages = false;
  if (ws->sat_slab_base != 0ULL && ws->sat_slab_cap >= 65536ULL) {
    sat_base = ws->sat_slab_base; sat_bytes = ws->sat_slab_cap;
  } else {
    u64 est_sat = ::sundance::cdcl::cdcl_var_slab_bytes(init_mv) +
                  static_cast<u64>(init_cl) * 64ULL +
                  static_cast<u64>(ws->n_cl_lits) * 16ULL + 16384ULL;
    u64 half_ar = ((ws->cfg.heap_cap / 2ULL) & ~4095ULL) / 2ULL;
    u64 try_sz = 65536ULL;
    while (try_sz < est_sat * 2ULL && try_sz * 2ULL <= half_ar) { try_sz = try_sz * 2ULL; }
    if (try_sz > half_ar) {
      try_sz = 4096ULL;
      while (try_sz * 2ULL <= half_ar) { try_sz = try_sz * 2ULL; }
    }
    while (try_sz >= 32768ULL && sat_base == 0ULL) {
      sat_base = sd_pages_realloc(ws->heap, 0ULL, 0ULL, try_sz);
      if (sat_base != 0ULL) { sat_bytes = try_sz; } else { try_sz = try_sz >> 1ULL; }
    }
    if (sat_base == 0ULL) { ws->err = 1u; return LIRA_UNKNOWN; }
    own_pages = true;
  }
  ws->sat_dyn_used = 0ULL;
  bool ok = ::sundance::cdcl::cdcl_core_init_arena(
      &ws->sat, sat_base, sat_bytes, &ws->sat_dyn_used, init_mv, init_cl);
  if (!ok || ws->sat_dyn_used > (sat_bytes * 3ULL) / 4ULL) {
    ws->sat_dyn_used = 0ULL;
    init_mv = (ws->n_bvars < 32u) ? 32u : (ws->n_bvars + 8u);
    init_cl = (ws->n_clauses < 64u) ? 64u : (ws->n_clauses + 16u);
    ok = ::sundance::cdcl::cdcl_core_init_arena(
        &ws->sat, sat_base, sat_bytes, &ws->sat_dyn_used, init_mv, init_cl);
  }
  if (!ok) {
    if (own_pages) { sd_pages_free(ws->heap, sat_base, sat_bytes); }
    ws->err = 1u; return LIRA_UNKNOWN;
  }
  u64 res = ws_solve_loop(ws, out_buf, out_cap);
  if (res != LIRA_UNSAT && ws->cpcp_mode == 0u && out_buf != nullptr && out_cap >= 24ULL) {
    for (u64 z = 0ULL; z < 24ULL; z = z + 1ULL) { out_buf[z] = static_cast<u8>(0u); }
  }
  if (res == LIRA_SAT && ws->cpcp_mode == 1u && ws->n_bvars > 0u) {
    ws->bvar_val = reinterpret_cast<i8 *>(
        sd_bump_zalloc(ws->arena->bump, ws->n_bvars + 1u, 1ULL));
    if (ws->bvar_val == nullptr) { res = LIRA_UNKNOWN; }
    else {
      for (u32 b = 0u; b < ws->n_bvars; b = b + 1u) {
        ws->bvar_val[b] = ws->sat.lvals[(b + 1u) << 1u];
      }
    }
  }
  if (own_pages) { sd_pages_free(ws->heap, sat_base, sat_bytes); }
  return res;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_driver "
#include \"sundance_lira_smt2_ws.hpp\"

extern \"C\" void sundance_lira_enable_cutsat(u64 ctx_h, u32 en);

namespace sundance::lira {

u64 ws_delegate_to_cdclt(TermArena *ar, u32 max_loops, u8 *out_buf, u64 out_cap,
                         u64 heap_ptr, u64 heap_cap) {
  arena_mark_prob_end(*ar);
  u64 est_p = 64ULL + static_cast<u64>(ar->n_sorts + ar->n_syms + ar->n_nodes) * 16ULL +
              static_cast<u64>(ar->n_pool + ar->n_asserts + ar->n_dt) * 4ULL +
              static_cast<u64>(ar->n_lits) * 8ULL + 128ULL;
  est_p = (est_p + 63ULL) & (~63ULL);
  u64 arena_cap = (heap_cap / 2ULL) & ~4095ULL;
  if (est_p > heap_cap - arena_cap || heap_cap <= est_p + 262208ULL) { return LIRA_UNKNOWN; }
  u8 *pbuf = reinterpret_cast<u8 *>(heap_ptr + heap_cap - est_p);
  auto pr = arena_serialize_prob(*ar, pbuf, est_p);
  if (!pr.is_ok()) { return LIRA_UNKNOWN; }
  u64 pk = pr.value_unchecked() | (static_cast<u64>(max_loops) << 32ULL);
  return sundance_cdclt_solve_prob_bytes(pbuf, pk, out_buf, out_cap,
                                         reinterpret_cast<u8 *>(heap_ptr), heap_cap - est_p);
}

bool ws_translate_problem(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  u32 n_scan = (ws->orig_nn != 0u) ? ws->orig_nn : ar->n_nodes;
  for (u32 tid = 0u; tid < n_scan; tid = tid + 1u) {
    if (ws->reach[tid] == static_cast<u8>(0u)) { continue; }
    u32 sid = ar->nodes[tid].sort_id;
    if (sid == ar->sid_bool) {
      if (ws_translate_bool_node(ws, tid) == 0) { return false; }
    } else if (!ws_translate_arith_node(ws, tid)) {
      return false;
    }
  }
  if (ws->cpcp_mode != 0u) {
    return ws_cpcp_emit_assertions(ws) && (ws->err == 0u);
  }
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    if (ws->cap_dfs_scr == 0u) {
      u64 np0 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                              &ws->cap_dfs_scr, 1u, 4ULL);
      if (np0 == 0ULL) { return false; }
      ws->dfs_scr = reinterpret_cast<u32 *>(np0);
    }
    u32 sp = 1u; ws->dfs_scr[0] = ar->asserts[a];
    while (sp > 0u) {
      sp = sp - 1u; u32 cur = ws->dfs_scr[sp];
      if (node_op(ar->nodes[cur]) == NodeOp::AND) {
        u32 nc = node_nch(ar, cur);
        if (sp + nc > ws->cap_dfs_scr) {
          u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                                 &ws->cap_dfs_scr, sp + nc, 4ULL);
          if (np == 0ULL) { return false; }
          ws->dfs_scr = reinterpret_cast<u32 *>(np);
        }
        for (u32 k = nc; k > 0u; k = k - 1u) {
          ws->dfs_scr[sp] = node_ch(ar, cur, k - 1u); sp = sp + 1u;
        }
      } else {
        i32 lit = ws->tid_to_lit[cur];
        if (lit == 0 || !ws_add_cl1(ws, lit)) { return false; }
      }
    }
  }
  return ws->err == 0u;
}

bool ws_init_arrays(SmtLiraWs *ws, TermArena *ar) {
  PageBump *b = ar->bump; ws->arena = ar; ws->heap = b->heap;
  ws_rat_zero(&ws->rat_zero);
  ws->rat_one.w0 = 1ULL; ws->rat_one.w1 = 1ULL; ws->rat_one.is_big = 0u;
  ws->rat_neg1.w0 = static_cast<u64>(-1LL); ws->rat_neg1.w1 = 1ULL; ws->rat_neg1.is_big = 0u;
  u32 nn = ar->n_nodes + 1u; u32 nsy = (ar->n_syms > 0u) ? ar->n_syms : 1u;
  ws->orig_ns = ar->n_sorts; ws->orig_nsy = ar->n_syms; ws->orig_nn = ar->n_nodes;
  ws->orig_np = ar->n_pool;  ws->orig_nl = ar->n_lits;  ws->orig_na = ar->n_asserts;
  ws->reach = reinterpret_cast<u8 *>(sd_bump_zalloc(b, nn, 8ULL));
  ws->sym_to_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  ws->sym_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  if (ws->reach == nullptr || ws->sym_to_bvar == nullptr ||
      ws->sym_to_lvar == nullptr || !ws_ensure_tid_cap(ws, nn + 16u)) { return false; }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    ws->sym_to_bvar[i] = WS_NONE_U32; ws->sym_to_lvar[i] = WS_NONE_U32;
  }
  return true;
}

bool ws_load_src_or_fe(TermArena *ar, const u8 *src, u64 raw_len, u32 qplus1) {
  if (qplus1 == 0u && raw_len >= 168ULL &&
      read_u32_le(src + 0ULL) == 1u && read_u32_le(src + 4ULL) == 0u) {
    if (read_u32_le(src + 96ULL) > 1u) { return false; }
    u32 poff = read_u32_le(src + 48ULL);
    u32 plen = read_u32_le(src + 52ULL);
    if (poff == 104u && plen >= 64u &&
        static_cast<u64>(poff) + static_cast<u64>(plen) <= raw_len &&
        read_u32_le(src + poff) == CPC_PROB_MAGIC) {
      return load_prob_bytes(*ar, src + poff, static_cast<u64>(plen)).is_ok();
    }
  }
  if (qplus1 == 0u) {
    return load_input_bytes(*ar, src, raw_len).is_ok() && ar->n_check_sats <= 1u;
  }
  return parse_smtlib2_query(*ar, src, raw_len, qplus1 - 1u).is_ok();
}

extern \"C\" u64 sundance_lira_solve_smt2_cfg(u64 in_ptr, u64 in_len, u64 out_ptr,
                                            u64 heap_ptr, const LiraSmt2Cfg *cfg) {
  if (in_ptr == 0ULL || heap_ptr == 0ULL || cfg == nullptr) { return LIRA_UNKNOWN; }
  u8 *out_buf = reinterpret_cast<u8 *>(out_ptr);
  if (out_buf != nullptr && cfg->out_cap >= 24ULL) {
    for (u64 i = 0ULL; i < 24ULL; i = i + 1ULL) { out_buf[i] = static_cast<u8>(0u); }
  }
  if (cfg->heap_cap < 131072ULL) { return LIRA_UNKNOWN; }
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL;
  u64 sat_cap = (cfg->heap_cap >= 16777216ULL)
                  ? (((cfg->heap_cap * 3ULL) / 16ULL) & ~4095ULL) : 0ULL;
  u64 lira_cap = cfg->heap_cap - arena_cap - sat_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  if (sd_bump_init(bump, heap_ptr + 64ULL, arena_cap - 64ULL) == 0u) { return LIRA_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok() ||
      !ws_load_src_or_fe(ar, reinterpret_cast<const u8 *>(in_ptr), in_len, 0u) ||
      !ws_init_arrays(ws, ar)) { return LIRA_UNKNOWN; }
  ws->sat_slab_base = (sat_cap > 0ULL) ? (heap_ptr + arena_cap) : 0ULL;
  ws->sat_slab_cap = sat_cap; ws->close_slab_cap = sat_cap + lira_cap;
  ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  if (!ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  if (ws->has_uf_or_usort != 0u) {
    return ws_delegate_to_cdclt(ar, cfg->max_loops, out_buf, cfg->out_cap | (1ULL << 62ULL),
                                heap_ptr, cfg->heap_cap);
  }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap + sat_cap),
                                    lira_cap, cfg->max_bb_depth, cfg->max_bb_nodes,
                                    cfg->max_pivots);
  if (ctx_h == 0ULL) { return LIRA_UNKNOWN; }
  if (out_buf == nullptr || cfg->out_cap < 24ULL) { sundance_lira_enable_cutsat(ctx_h, 1u); }
  ws->ctx_h = ctx_h;
  ws->pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(ctx_h));
  if (ws->pool == nullptr || !ws_translate_problem(ws)) { return LIRA_UNKNOWN; }
  if (ws->has_nl != 0u) {
    ws->nl_ok = reinterpret_cast<u8 *>(sd_bump_zalloc(bump, ar->n_nodes, 8ULL));
    ws->nl_vals = reinterpret_cast<WsRat *>(
      sd_bump_zalloc(bump, static_cast<u64>(ar->n_nodes) * sizeof(WsRat), 8ULL));
    if (ws->nl_ok == nullptr || ws->nl_vals == nullptr) { return LIRA_UNKNOWN; }
  }
  return ws_solve(ws, out_buf, cfg->out_cap);
}

extern \"C\" u64 sundance_lira_solve_smt2(u64 in_ptr, u64 in_len, u64 out_ptr, u64 out_cap,
                                        u64 heap_ptr, u64 heap_cap) {
  if (heap_ptr == 0ULL || heap_cap < 131072ULL) { return LIRA_UNKNOWN; }
  LiraSmt2Cfg *cfg = reinterpret_cast<LiraSmt2Cfg *>(heap_ptr + heap_cap - 32ULL);
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = (out_ptr == 0ULL) ? 0ULL : out_cap;
  cfg->max_loops = 65536u; cfg->max_bb_depth = 64u;
  cfg->max_bb_nodes = 16384u; cfg->max_pivots = 32768u;
  return sundance_lira_solve_smt2_cfg(in_ptr, in_len, out_ptr, heap_ptr, cfg);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp_out "
#include \"sundance_lira_smt2_ws.hpp\"
extern \"C\" void sundance_lira_enable_cutsat(u64 ctx_h, u32 en);
namespace sundance::lira {

u64 ws_delegate_to_cdclt(TermArena *ar, u32 max_loops, u8 *out_buf, u64 out_cap,
                         u64 heap_ptr, u64 heap_cap);

static constexpr u32 LRMD_MAGIC_U32 = 0x444D524Cu;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;

static u64 ws_emit_lrmd_model(SmtLiraWs *ws, u8 *dst, u64 cap) {
  if (cap < 24ULL) { return 0ULL; }
  TermArena const *ar = ws->arena; u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN || sym_arity(sy) > 0u) { continue; }
    u32 sk = 3u;
    if (sy.ret_sort == ar->sid_bool) {
      sk = 0u; u32 bv = ws->sym_to_bvar[s];
      ws->br_scr0.num = (bv != WS_NONE_U32 && ws->bvar_val != nullptr && ws->bvar_val[bv] > 0)
                          ? BI_ONE : BI_ZERO;
      ws->br_scr0.den = BI_ONE;
    } else if (sy.ret_sort == ar->sid_int || sy.ret_sort == ar->sid_real) {
      sk = (sy.ret_sort == ar->sid_int) ? 1u : 2u; u32 lv = ws->sym_to_lvar[s];
      if (lv != WS_NONE_U32) {
        if (!ws_get_model_rat(ws, lv, &ws->r_scr[0]) ||
            !ws_rat_to_bigrat(ws, &ws->r_scr[0], &ws->br_scr0)) { return 0ULL; }
      } else { ws->br_scr0.num = BI_ZERO; ws->br_scr0.den = BI_ONE; }
    }
    if (sk > 2u || pos >= cap) { return 0ULL; }
    u64 n = sundance_lira_write_rat_entry(ws->ctx_h, s | (sk << 28u), &ws->br_scr0,
                                          dst + pos, cap - pos);
    if (n == 0ULL) { return 0ULL; }
    pos = pos + n; n_ent = n_ent + 1u;
  }
  u64 tot = (pos + 7ULL) & ~7ULL;
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
  write_u32_le(dst + 0ULL, LRMD_MAGIC_U32); write_u32_le(dst + 4ULL, 1u);
  write_u32_le(dst + 8ULL, n_ent);          write_u32_le(dst + 12ULL, static_cast<u32>(tot));
  return tot;
}

static void ws_write_scpr(u8 *dst, u32 v_and_f, u32 plen, u32 poff, u32 paylen, u32 nst) {
  write_u32_le(dst + 0ULL,  SCPR_MAGIC_U32); write_u32_le(dst + 4ULL,  v_and_f & 0xFFFFu);
  write_u32_le(dst + 8ULL,  32u);            write_u32_le(dst + 12ULL, plen);
  write_u32_le(dst + 16ULL, poff);           write_u32_le(dst + 20ULL, paylen);
  write_u32_le(dst + 24ULL, nst);            write_u32_le(dst + 28ULL, v_and_f >> 16u);
}

u64 ws_cpcp_finalize(SmtLiraWs *ws, u64 verdict, u8 *out_buf, u64 out_cap) {
  if (out_buf == nullptr || out_cap < 128ULL ||
      (verdict != LIRA_SAT && verdict != LIRA_UNSAT) ||
      (verdict == LIRA_UNSAT && ws->cpcp_unprovable != 0u)) { return LIRA_UNKNOWN; }
  TermArena *ar = ws->arena; u32 false_tid = ar->tid_false;
  if (verdict == LIRA_SAT) {
    ar->n_sorts = ws->orig_ns; ar->n_syms = ws->orig_nsy; ar->n_nodes = ws->orig_nn;
    ar->n_pool = ws->orig_np;  ar->n_lits = ws->orig_nl;  ar->n_asserts = ws->orig_na;
  }
  if (verdict == LIRA_UNSAT) {
    auto fr = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
    if (!fr.is_ok()) { return LIRA_UNKNOWN; }
    false_tid = fr.value_unchecked();
  }
  arena_mark_prob_end(*ar);
  auto pr = arena_serialize_prob(*ar, out_buf + 32ULL, out_cap - 32ULL);
  if (!pr.is_ok()) { return LIRA_UNKNOWN; }
  u64 plen = pr.value_unchecked(); u64 pay_off = (32ULL + plen + 7ULL) & ~7ULL;
  if (pay_off >= out_cap) { return LIRA_UNKNOWN; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { out_buf[z] = static_cast<u8>(0u); }
  u8 *pay = out_buf + pay_off; u64 pay_cap = out_cap - pay_off;
  if (verdict == LIRA_SAT) {
    u64 mlen = ws_emit_lrmd_model(ws, pay, pay_cap);
    if (mlen == 0ULL) { return LIRA_UNKNOWN; }
    ws_write_scpr(out_buf, 10u, static_cast<u32>(plen), static_cast<u32>(pay_off),
                  static_cast<u32>(mlen), 0u);
    return LIRA_SAT;
  }
  if (ws->saw_top_false != 0u) {
    u32 ns_f = ws->top_false_steps; u32 nw_f = ws->top_false_words;
    u64 c_ax = (64ULL + static_cast<u64>(nw_f) * 4ULL + 7ULL) & ~7ULL;
    u64 c_tot = (c_ax + static_cast<u64>(ws->n_cert_aux) + 7ULL) & ~7ULL;
    if (c_tot > pay_cap) { return LIRA_UNKNOWN; }
    for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { pay[z] = static_cast<u8>(0u); }
    u32 max_d = 0u; u32 dcur = 0u; u32 pw = 0u;
    for (u32 si = 0u; si < ns_f && pw + 4u <= nw_f; si = si + 1u) {
      u32 sop = ws->step_words[pw] & 0xFFFFu;
      pw = pw + 4u + ws->step_words[pw + 2u] + ws->step_words[pw + 3u];
      if (sop == 0x0003u) { dcur = dcur + 1u; if (dcur > max_d) { max_d = dcur; } }
      else if (sop == 0x0004u && dcur > 0u) { dcur = dcur - 1u; }
    }
    write_u32_le(pay + 0ULL,  0x50435043u); write_u32_le(pay + 4ULL,  1u);
    write_u32_le(pay + 28ULL, ns_f);        write_u32_le(pay + 32ULL, nw_f);
    write_u32_le(pay + 36ULL, max_d);
    write_u32_le(pay + 40ULL, 65536u); write_u32_le(pay + 44ULL, ws->n_cert_aux);
    for (u32 i = 0u; i < nw_f; i = i + 1u) {
      write_u32_le(pay + 64ULL + static_cast<u64>(i) * 4ULL, ws->step_words[i]);
    }
    for (u32 b = 0u; b < ws->n_cert_aux; b = b + 1u) { pay[c_ax + b] = ws->cert_aux[b]; }
    ws_write_scpr(out_buf, 20u | (1u << 16u), static_cast<u32>(plen),
                  static_cast<u32>(pay_off), static_cast<u32>(c_tot), ns_f);
    return LIRA_UNSAT;
  }
  u32 *v2t = reinterpret_cast<u32 *>(
    sd_bump_zalloc(ar->bump, static_cast<u64>(ws->n_bvars + 2u) * 4ULL, 8ULL));
  if (v2t == nullptr) { return LIRA_UNKNOWN; }
  for (u32 b = 0u; b < ws->n_bvars; b = b + 1u) {
    u32 t = ws->bvars[b].tid; v2t[b + 1u] = (t < ar->n_nodes) ? t : false_tid;
  }
  ws->close_req.var_to_tid = v2t; ws->close_req.cl_off = ws->base_cl_off;
  ws->close_req.cl_len = ws->base_cl_len; ws->close_req.cl_lits = ws->base_lits;
  ws->close_req.step_words = ws->step_words; ws->close_req.pre_aux = ws->cert_aux;
  ws->close_req.false_tid = false_tid; ws->close_req.n_vars = ws->n_bvars;
  ws->close_req.n_clauses = ws->n_base_cl; ws->close_req.n_steps = ws->n_cpcp_steps;
  ws->close_req.n_step_words = ws->n_step_words; ws->close_req.pre_aux_len = ws->n_cert_aux;
  ws->close_req.scratch_base = ws->sat_slab_base; ws->close_req.scratch_cap = ws->close_slab_cap;
  u64 clen = sundance_lira_close_cpcp_lrat(ws->heap, &ws->close_req, pay, pay_cap);
  if (clen == 0ULL) { return LIRA_UNKNOWN; }
  ws_write_scpr(out_buf, 20u | (1u << 16u), static_cast<u32>(plen),
                static_cast<u32>(pay_off), static_cast<u32>(clen), ws->n_cpcp_steps + 1u);
  return LIRA_UNSAT;
}

extern \"C\" u64 sundance_lira_solve_cpcp_cfg(u64 in_ptr, u64 in_len_and_query, u64 out_ptr,
                                              u64 heap_ptr, const LiraSmt2Cfg *cfg) {
  if (in_ptr == 0ULL || heap_ptr == 0ULL || cfg == nullptr) {
    return LIRA_UNKNOWN;
  }
  bool solve_only = (out_ptr == 0ULL);
  u64 raw_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 qplus1 = static_cast<u32>(in_len_and_query >> 32ULL);
  u8 *out_buf = reinterpret_cast<u8 *>(out_ptr);
  if ((!solve_only && cfg->out_cap < 128ULL) || cfg->heap_cap < 262144ULL) { return LIRA_UNKNOWN; }
  if (!solve_only) {
    for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_buf[i] = static_cast<u8>(0u); }
  }
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL;
  u64 sat_cap = (cfg->heap_cap >= 16777216ULL)
                  ? (((cfg->heap_cap * 3ULL) / 16ULL) & ~4095ULL) : 0ULL;
  u64 lira_cap = cfg->heap_cap - arena_cap - sat_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  if (sd_bump_init(bump, heap_ptr + 64ULL, arena_cap - 64ULL) == 0u) { return LIRA_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok()) { return LIRA_UNKNOWN; }
  const u8 *src = reinterpret_cast<const u8 *>(in_ptr);
  if (!ws_load_src_or_fe(ar, src, raw_len, qplus1) || !ws_init_arrays(ws, ar)) {
    return LIRA_UNKNOWN;
  }
  ws->sat_slab_base = (sat_cap > 0ULL) ? (heap_ptr + arena_cap) : 0ULL;
  ws->sat_slab_cap = sat_cap; ws->close_slab_cap = sat_cap + lira_cap;
  ws->cpcp_mode = solve_only ? 2u : 1u;
  ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  if (!ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  if (ws->has_uf_or_usort != 0u) {
    return ws_delegate_to_cdclt(ar, cfg->max_loops, solve_only ? nullptr : out_buf,
                                solve_only ? 0ULL : cfg->out_cap, heap_ptr, cfg->heap_cap);
  }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap + sat_cap),
                                    lira_cap, cfg->max_bb_depth, cfg->max_bb_nodes,
                                    cfg->max_pivots);
  if (ctx_h == 0ULL) { return LIRA_UNKNOWN; }
  sundance_lira_enable_cutsat(ctx_h, 1u);
  ws->ctx_h = ctx_h; ws->pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(ctx_h));
  if (ws->pool == nullptr || !ws_translate_problem(ws)) { return LIRA_UNKNOWN; }
  if (ws->has_nl != 0u) {
    ws->nl_ok = reinterpret_cast<u8 *>(sd_bump_zalloc(bump, ws->orig_nn + 1u, 8ULL));
    ws->nl_vals = reinterpret_cast<WsRat *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->orig_nn + 1u) * sizeof(WsRat), 8ULL));
    if (ws->nl_ok == nullptr || ws->nl_vals == nullptr) { return LIRA_UNKNOWN; }
  }
  u64 v = ws_solve(ws, nullptr, 0ULL);
  if (solve_only) { return (v == LIRA_UNSAT && ws->cpcp_unprovable != 0u) ? LIRA_UNKNOWN : v; }
  return ws_cpcp_finalize(ws, v, out_buf, cfg->out_cap);
}

extern \"C\" u64 sundance_lira_solve_cpcp(u64 in_ptr, u64 in_len_and_query, u64 out_ptr,
                                          u64 out_cap, u64 heap_ptr, u64 heap_cap) {
  if (heap_ptr == 0ULL || heap_cap < 262144ULL) { return LIRA_UNKNOWN; }
  LiraSmt2Cfg *cfg = reinterpret_cast<LiraSmt2Cfg *>(heap_ptr + heap_cap - 32ULL);
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = (out_ptr == 0ULL) ? 0ULL : out_cap;
  cfg->max_loops = 4194304u; cfg->max_bb_depth = 64u;
  cfg->max_bb_nodes = 16384u; cfg->max_pivots = 131072u;
  return sundance_lira_solve_cpcp_cfg(in_ptr, in_len_and_query, out_ptr, heap_ptr, cfg);
}

extern \"C\" u64 sundance_lira_solve_fe_bytes(u64 fe_ptr, u64 fe_len_and_fuel,
                                            u64 out_ptr, u64 out_cap,
                                            u64 heap_ptr, u64 heap_cap) {
  u64 fe_len = fe_len_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(fe_len_and_fuel >> 32ULL);
  if (fe_ptr == 0ULL || fe_len < 168ULL || heap_ptr == 0ULL || heap_cap < 262144ULL) {
    return LIRA_UNKNOWN;
  }
  const u8 *fe = reinterpret_cast<const u8 *>(fe_ptr);
  if (read_u32_le(fe + 0ULL) != 1u) { return LIRA_UNKNOWN; }
  u32 poff = read_u32_le(fe + 48ULL); u32 plen = read_u32_le(fe + 52ULL);
  if (plen < 64u || static_cast<u64>(poff) + static_cast<u64>(plen) > fe_len) {
    return LIRA_UNKNOWN;
  }
  LiraSmt2Cfg *cfg = reinterpret_cast<LiraSmt2Cfg *>(heap_ptr + heap_cap - 32ULL);
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = (out_ptr == 0ULL) ? 0ULL : out_cap;
  cfg->max_loops = (fuel32 != 0u && fuel32 < 4194304u) ? fuel32 : 4194304u;
  cfg->max_bb_depth = 64u; cfg->max_bb_nodes = 16384u; cfg->max_pivots = 131072u;
  return sundance_lira_solve_cpcp_cfg(fe_ptr + poff, static_cast<u64>(plen),
                                      out_ptr, heap_ptr, cfg);
}

extern \"C\" u64 sundance_lira_solve_fe_only(u64 fe_ptr, u64 fe_len_and_fuel,
                                           u64 out_ptr, u64 out_cap,
                                           u64 heap_ptr, u64 heap_cap) {
  (void)out_ptr; (void)out_cap;
  return sundance_lira_solve_fe_bytes(fe_ptr, fe_len_and_fuel, 0ULL, 0ULL, heap_ptr, heap_cap);
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.LiraSmt2{Base,}`. -/
def liraSmt2Fns : List Fn :=
  lira_smt2_rat_fns ++ lira_smt2_lin_fns ++ lira_smt2_atoms_fns ++
  lira_smt2_ops_fns ++ lira_smt2_ops_lin_fns ++ lira_smt2_bool_fns ++
  lira_smt2_nl_fns ++ lira_smt2_cpcp_conf_fns ++
  lira_smt2_core_glue_fns ++ lira_smt2_driver_fns ++ lira_smt2_cpcp_out_fns

/-- Complete end-to-end SMT-LIB2 / `CPC1` LIRA+UF+witness function list. -/
def sundanceLiraFullFns : List Fn :=
  sundanceLiraCoreFns ++
  Header.sd_header_fns ++ Arena.sd_arena_fns ++ Parser.sd_parser_fns ++
  cdclTNoCoreFns ++ liraSmt2Fns

/-- Closed acyclic `LeanQbe.T.Module` for full LIRA+UF+SMT2 (`0` externs, `0` exits). -/
def sundanceLiraFullMod : LeanQbe.T.Module :=
  { fns := sundanceLiraFullFns, externs := [], exits := [] }

end

#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceLiraFullMod.externs.isEmpty
#guard sundanceLiraFullMod.exits.isEmpty
#guard (sundanceLiraFullFns.map Fn.name).eraseDups.length == sundanceLiraFullFns.length
#guard sundanceLiraFullMod.fns.all
  (fun f => !f.name.startsWith "sundance_lira_" || f.as.length <= 6)

public section

theorem liraSmt2Fns_wf : ∀ f ∈ liraSmt2Fns, f.Wf := by
  intro f hf
  simp only [liraSmt2Fns, List.append_assoc, List.mem_append] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h
  · exact lira_smt2_rat_fns_wf f h
  · exact lira_smt2_lin_fns_wf f h
  · exact lira_smt2_atoms_fns_wf f h
  · exact lira_smt2_ops_fns_wf f h
  · exact lira_smt2_ops_lin_fns_wf f h
  · exact lira_smt2_bool_fns_wf f h
  · exact lira_smt2_nl_fns_wf f h
  · exact lira_smt2_cpcp_conf_fns_wf f h
  · exact lira_smt2_core_glue_fns_wf f h
  · exact lira_smt2_driver_fns_wf f h
  · exact lira_smt2_cpcp_out_fns_wf f h

theorem sundanceLiraFullMod_wf : ∀ f ∈ sundanceLiraFullMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceLiraFullMod, sundanceLiraFullFns, List.append_assoc, List.mem_append] at hf
  rcases hf with h | h | h | h | h | h
  · exact sundanceLiraCoreMod_wf f h
  · exact Header.sd_header_fns_wf f h
  · exact Arena.sd_arena_fns_wf f h
  · exact Parser.sd_parser_fns_wf f h
  · exact cdclTNoCore_fns_wf f h
  · exact liraSmt2Fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.LiraSmt2
