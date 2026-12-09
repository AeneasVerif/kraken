/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.LiraSmt2Base
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2Base
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.LiraSmt2`: SMT-LIB2 / `CPC1` LIRA+UF Frontend (`BigRat` + Linearizations)

Data-pure, acyclic `C0++` (`0` recursion, `0` stack `alloca`, `<= 6` args per function):
1. Exact 63-bit `i64` fast path with seamless `Std.BigNum` (`BiPool`/`BigRat`) fallback via
   `sundance_lira_add_hyp_bignum` / `sundance_lira_get_model_bignum`; rejects legacy 2-limb
   `REAL_LIT` (`a1 == 2u`) and non-canonical literals matching `Cpc.Wire.limbsToRat?`.
2. Exact linearizations: Bool/Int/Real `ITE`, `INT_ABS`/`REAL_ABS`, `TO_INT`, `IS_INT`, and
   constant-divisor Boute Euclidean `INT_DIV`/`INT_MOD` (including `(_ divisible k)`).
3. Configurable 1-UIP CDCL(T) (`sundance_lira_solve_smt2_cfg`) + lazy UF Ackermann + fail-closed
   `UNKNOWN (0)` on unsupported theories/ops and uncertified non-linear models.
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
        if (bv == WS_NONE_U32 || ws->assign[bv] == 0) { return false; }
        ws->nl_ok[tid] = static_cast<u8>((ws->assign[bv] > 0) ? 3u : 2u);
      } else {
        u32 lv = ws->sym_to_lvar[nd.a0];
        if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->nl_vals[tid])) { return false; }
        ws->nl_ok[tid] = static_cast<u8>(1u);
      }
    } else if (op == NodeOp::SYM_APP) {
      u32 lv = ws->tid_to_lvar[tid];
      if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->nl_vals[tid])) { return false; }
      ws->nl_ok[tid] = static_cast<u8>(1u);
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
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    SymAppEnt const &a = ws->sym_apps[i];
    for (u32 j = i + 1u; j < ws->n_sym_apps; j = j + 1u) {
      SymAppEnt const &b = ws->sym_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args ||
          ws_rat_cmp(ws, &ws->nl_vals[a.tid], &ws->nl_vals[b.tid]) == 0) { continue; }
      bool same = true;
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
        bool e = (ar->nodes[ua].sort_id == ar->sid_bool) ? (ws->nl_ok[ua] == ws->nl_ok[ub])
                   : (ws_rat_cmp(ws, &ws->nl_vals[ua], &ws->nl_vals[ub]) == 0);
        if (!e) { same = false; break; }
      }
      if (same) { return false; }
    }
  }
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    if (ws->nl_ok[ar->asserts[a]] != static_cast<u8>(3u)) { return false; }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_driver "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

bool ws_translate_problem(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  u32 n_scan = (ws->orig_nn != 0u) ? ws->orig_nn : ar->n_nodes;
  for (u32 tid = 0u; tid < n_scan; tid = tid + 1u) {
    if (ws->reach[tid] == static_cast<u8>(0u)) { continue; }
    if (ar->nodes[tid].sort_id == ar->sid_bool) {
      i32 bl = (ws->cpcp_mode != 0u) ? ws_cpcp_translate_bool_node(ws, tid)
                                     : ws_translate_bool_node(ws, tid);
      if (bl == 0) { return false; }
    } else {
      if (!ws_translate_arith_node(ws, tid)) { return false; }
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

static bool ws_ensure_sat_cap(SmtLiraWs *ws) {
  u32 need = ws->n_bvars + 64u;
  if (need <= ws->cap_sat) { return true; }
  u32 oc = ws->cap_sat; u32 nc = (oc < 256u) ? 256u : oc;
  while (nc < need) { nc = nc * 2u; }
  u64 o_c = static_cast<u64>(oc); u64 n_c = static_cast<u64>(nc);
  u64 p0 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->assign), o_c, n_c);
  u64 p1 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->var_lvl), o_c * 4ULL, n_c * 4ULL);
  u64 p2 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->reason), o_c * 4ULL, n_c * 4ULL);
  u64 p3 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->ana_seen), o_c, n_c);
  u64 p4 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->trail), o_c * 4ULL, n_c * 4ULL);
  u64 p5 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->lvl_head),
                            (oc == 0u ? 0ULL : (o_c + 2ULL) * 4ULL), (n_c + 2ULL) * 4ULL);
  if (p0 == 0ULL || p1 == 0ULL || p2 == 0ULL || p3 == 0ULL || p4 == 0ULL || p5 == 0ULL) {
    ws->err = 1u; return false;
  }
  ws->assign = reinterpret_cast<i8 *>(p0); ws->var_lvl = reinterpret_cast<u32 *>(p1);
  ws->reason = reinterpret_cast<u32 *>(p2); ws->ana_seen = reinterpret_cast<u8 *>(p3);
  ws->trail = reinterpret_cast<i32 *>(p4); ws->lvl_head = reinterpret_cast<u32 *>(p5);
  for (u32 i = oc; i < nc; i = i + 1u) {
    ws->assign[i] = static_cast<i8>(0); ws->ana_seen[i] = static_cast<u8>(0u);
    ws->reason[i] = WS_NONE_U32;
  }
  ws->cap_sat = nc;
  return true;
}

static void ws_backtrack(SmtLiraWs *ws, u32 target_lvl) {
  if (target_lvl >= ws->cur_lvl) { return; }
  u32 stop = ws->lvl_head[target_lvl + 1u];
  while (ws->trail_len > stop) {
    ws->trail_len = ws->trail_len - 1u;
    u32 bv = lit_to_bv(ws->trail[ws->trail_len]);
    ws->assign[bv] = static_cast<i8>(0); ws->reason[bv] = WS_NONE_U32;
  }
  ws->qhead = ws->trail_len; ws->cur_lvl = target_lvl;
  sundance_lira_backtrack(ws->ctx_h, target_lvl);
}

static bool ws_enqueue(SmtLiraWs *ws, i32 lit, u32 ante) {
  u32 bv = lit_to_bv(lit);
  i8 want = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  if (ws->assign[bv] != static_cast<i8>(0)) { return ws->assign[bv] == want; }
  ws->assign[bv] = want; ws->var_lvl[bv] = ws->cur_lvl; ws->reason[bv] = ante;
  ws->trail[ws->trail_len] = lit; ws->trail_len = ws->trail_len + 1u;
  return true;
}

static u32 ws_propagate(SmtLiraWs *ws) {
  ws->prop_conf_cl = WS_NONE_U32;
  while (true) {
    while (ws->qhead < ws->trail_len) {
      i32 lit = ws->trail[ws->qhead]; ws->qhead = ws->qhead + 1u;
      BVarInfo const &b = ws->bvars[lit_to_bv(lit)];
      u32 hid = (lit > 0) ? b.pos_hyp : b.neg_hyp;
      if (hid != WS_NONE_U32) {
        ws->t_dirty = 1u;
        if (sundance_lira_assert_hyp(ws->ctx_h, hid) == 0u) { return 1u; }
      }
    }
    bool prop = false;
    for (u32 ci = 0u; ci < ws->n_clauses; ci = ci + 1u) {
      u32 off = ws->clauses[ci].off; u32 len = ws->clauses[ci].len;
      bool sat = false; u32 n_un = 0u; i32 un_lit = 0;
      for (u32 k = 0u; k < len; k = k + 1u) {
        i32 l = ws->cl_lits[off + k]; i8 v = ws->assign[lit_to_bv(l)];
        if (v == ((l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1))) { sat = true; break; }
        if (v == static_cast<i8>(0)) { n_un = n_un + 1u; un_lit = l; }
      }
      if (sat) { continue; }
      if (n_un == 0u) { ws->prop_conf_cl = ci; return 2u; }
      if (n_un == 1u) {
        if (!ws_enqueue(ws, un_lit, ci)) { ws->prop_conf_cl = ci; return 2u; }
        prop = true;
      }
    }
    if (!prop && ws->qhead >= ws->trail_len) { return 0u; }
  }
}

static u32 ws_analyze_and_learn(SmtLiraWs *ws, const i32 *init_lits, u32 n_init) {
  u32 max_lvl = 0u;
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    u32 vl = ws->var_lvl[lit_to_bv(init_lits[i])];
    if (vl > max_lvl) { max_lvl = vl; }
  }
  if (n_init == 0u || max_lvl == 0u) { return 1u; }
  if (max_lvl < ws->cur_lvl) { ws_backtrack(ws, max_lvl); }
  u32 out_len = 1u; u32 path_c = 0u;
  for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->ana_seen[i] = static_cast<u8>(0u); }
  for (u32 i = 0u; i < n_init; i = i + 1u) {
    i32 l = init_lits[i]; u32 bv = lit_to_bv(l);
    if (ws->ana_seen[bv] == static_cast<u8>(0u)) {
      ws->ana_seen[bv] = static_cast<u8>(1u);
      if (ws->var_lvl[bv] == max_lvl) { path_c = path_c + 1u; }
      else if (ws->var_lvl[bv] > 0u) {
        if (!ws_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = l; out_len = out_len + 1u;
      }
    }
  }
  u32 idx = ws->trail_len; i32 uip = 0;
  while (idx > 0u) {
    idx = idx - 1u; i32 p = ws->trail[idx]; u32 pv = lit_to_bv(p);
    if (ws->ana_seen[pv] == static_cast<u8>(0u)) { continue; }
    ws->ana_seen[pv] = static_cast<u8>(0u); path_c = path_c - 1u;
    u32 rcl = ws->reason[pv];
    if (path_c == 0u || rcl == WS_NONE_U32) { uip = -p; break; }
    u32 roff = ws->clauses[rcl].off; u32 rlen = ws->clauses[rcl].len;
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      i32 q = ws->cl_lits[roff + k]; u32 qv = lit_to_bv(q);
      if (qv == pv || ws->ana_seen[qv] != static_cast<u8>(0u) || ws->var_lvl[qv] == 0u) {
        continue;
      }
      ws->ana_seen[qv] = static_cast<u8>(1u);
      if (ws->var_lvl[qv] == max_lvl) { path_c = path_c + 1u; }
      else {
        if (!ws_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = q; out_len = out_len + 1u;
      }
    }
  }
  if (!ws_ensure_conf_scr(ws, 1u)) { return 2u; }
  ws->conf_scr[0] = uip;
  u32 bt_lvl = 0u;
  for (u32 i = 1u; i < out_len; i = i + 1u) {
    u32 vl = ws->var_lvl[lit_to_bv(ws->conf_scr[i])];
    if (vl > bt_lvl) { bt_lvl = vl; }
  }
  if (!ws_add_clause(ws, ws->conf_scr, out_len)) { return 2u; }
  u32 cnew = ws->n_clauses - 1u;
  ws_backtrack(ws, bt_lvl);
  return ws_enqueue(ws, uip, cnew) ? 0u : 1u;
}

static u32 ws_extract_and_learn_theory(SmtLiraWs *ws) {
  if (!ws_ensure_conf_scr(ws, 1024u)) { return 2u; }
  u32 nc = sundance_lira_extract_conflict_lits(ws->ctx_h, ws->conf_scr, ws->cap_conf_scr);
  if (nc == 0u && ws->cur_lvl != 0u) { return 2u; }
  if (nc > ws->cap_dfs_scr) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr),
                           &ws->cap_dfs_scr, nc + 1u, 4ULL);
    if (np == 0ULL) { return 2u; }
    ws->dfs_scr = reinterpret_cast<u32 *>(np);
  }
  i32 *copy = reinterpret_cast<i32 *>(ws->dfs_scr);
  for (u32 i = 0u; i < nc; i = i + 1u) { copy[i] = ws->conf_scr[i]; }
  if (ws->cpcp_mode != 0u) {
    ws_cpcp_record_theory_conflict(ws, copy, nc);
  }
  return (ws->cur_lvl == 0u) ? 1u : ws_analyze_and_learn(ws, copy, nc);
}

static i32 ws_pick_decision(SmtLiraWs *ws) {
  for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
    for (u32 bv = 0u; bv < ws->n_bvars; bv = bv + 1u) {
      if (ws->assign[bv] != static_cast<i8>(0)) { continue; }
      if (pass == 0u && ws->bvars[bv].kind == BV_GUARD) { continue; }
      return bv_pos_lit(bv);
    }
  }
  return 0;
}

u64 ws_solve(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  ws->t_dirty = 1u;
  for (u32 loops = 0u; loops < ws->cfg.max_loops; loops = loops + 1u) {
    if (!ws_ensure_sat_cap(ws)) { return LIRA_UNKNOWN; }
    u32 pr = ws_propagate(ws);
    if (pr == 1u || pr == 2u) {
      u32 res = 2u;
      if (pr == 1u) {
        if (sundance_lira_check_lira(ws->ctx_h) != LIRA_UNSAT) { return LIRA_UNKNOWN; }
        res = ws_extract_and_learn_theory(ws);
      } else {
        u32 ci = ws->prop_conf_cl;
        res = ws_analyze_and_learn(ws, ws->cl_lits + ws->clauses[ci].off, ws->clauses[ci].len);
      }
      if (res == 1u) {
        if (ws->nl_incomplete != 0u) { return LIRA_UNKNOWN; }
        if (ws->cpcp_mode == 0u && pr == 1u && out_buf != nullptr &&
            out_cap >= 24ULL && ws->cur_lvl == 0u) {
          sundance_lira_emit_witness(ws->ctx_h, out_buf, out_cap, 1u);
        }
        return LIRA_UNSAT;
      }
      if (res == 2u) { return LIRA_UNKNOWN; }
      continue;
    }
    if (ws->t_dirty != 0u) {
      ws->t_dirty = 0u; u64 rc = sundance_lira_check_lira(ws->ctx_h);
      if (rc == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
      if (rc == LIRA_UNSAT) {
        if (ws->cur_lvl == 0u) {
          if (ws->nl_incomplete != 0u) { return LIRA_UNKNOWN; }
          if (ws->cpcp_mode != 0u) { ws_extract_and_learn_theory(ws); }
          if (ws->cpcp_mode == 0u && out_buf != nullptr && out_cap >= 24ULL) {
            sundance_lira_emit_witness(ws->ctx_h, out_buf, out_cap, 1u);
          }
          return LIRA_UNSAT;
        }
        u32 res = ws_extract_and_learn_theory(ws);
        if (res == 1u) { return (ws->nl_incomplete != 0u) ? LIRA_UNKNOWN : LIRA_UNSAT; }
        if (res == 2u) { return LIRA_UNKNOWN; }
        continue;
      }
    }
    i32 dec = ws_pick_decision(ws);
    if (dec != 0) {
      if (sundance_lira_push(ws->ctx_h) == 0u) { return LIRA_UNKNOWN; }
      ws->cur_lvl = ws->cur_lvl + 1u; ws->lvl_head[ws->cur_lvl] = ws->trail_len;
      ws_enqueue(ws, dec, WS_NONE_U32); continue;
    }
    if (ws->cpcp_mode != 0u && ws_cpcp_check_neq_model(ws)) {
      if (ws->err != 0u) { return LIRA_UNKNOWN; }
      ws_backtrack(ws, 0u); ws->t_dirty = 1u; continue;
    }
    if (ws->n_sym_apps > 1u && ws_check_uf_congruence(ws)) {
      if (ws->err != 0u) { return LIRA_UNKNOWN; }
      ws_backtrack(ws, 0u); ws->t_dirty = 1u; continue;
    }
    if (ws->has_nl != 0u) {
      if (ws_verify_nl_model(ws)) { return LIRA_SAT; }
      ws->nl_incomplete = 1u;
      if (ws->cur_lvl == 0u) { return LIRA_UNKNOWN; }
      u32 dl_cnt = 0u;
      for (u32 i = 0u; i < ws->trail_len; i = i + 1u) {
        u32 bv = lit_to_bv(ws->trail[i]);
        if (ws->reason[bv] == WS_NONE_U32 && ws->var_lvl[bv] > 0u) {
          if (!ws_ensure_conf_scr(ws, dl_cnt + 1u)) { return LIRA_UNKNOWN; }
          ws->conf_scr[dl_cnt] = -ws->trail[i]; dl_cnt = dl_cnt + 1u;
        }
      }
      if (ws_analyze_and_learn(ws, ws->conf_scr, dl_cnt) != 0u) { return LIRA_UNKNOWN; }
      continue;
    }
    return LIRA_SAT;
  }
  return LIRA_UNKNOWN;
}

bool ws_init_arrays(SmtLiraWs *ws, TermArena *ar) {
  PageBump *b = ar->bump; ws->arena = ar; ws->heap = b->heap;
  ws_rat_zero(&ws->rat_zero);
  ws->rat_one.w0 = 1ULL; ws->rat_one.w1 = 1ULL; ws->rat_one.is_big = 0u;
  ws->rat_neg1.w0 = static_cast<u64>(-1LL); ws->rat_neg1.w1 = 1ULL; ws->rat_neg1.is_big = 0u;
  u32 nn = ar->n_nodes + 1u; u32 nsy = (ar->n_syms > 0u) ? ar->n_syms : 1u;
  ws->orig_nn = ar->n_nodes;
  ws->reach = reinterpret_cast<u8 *>(sd_bump_zalloc(b, nn, 8ULL));
  ws->aff = reinterpret_cast<AffForm *>(
    sd_bump_zalloc(b, static_cast<u64>(nn) * sizeof(AffForm), 8ULL));
  ws->aff_ready = reinterpret_cast<u8 *>(sd_bump_zalloc(b, nn, 8ULL));
  ws->sym_to_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  ws->sym_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  ws->tid_to_lit = reinterpret_cast<i32 *>(sd_bump_zalloc(b, static_cast<u64>(nn) * 4ULL, 8ULL));
  ws->tid_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nn) * 4ULL, 8ULL));
  ws->to_int_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nn) * 4ULL, 8ULL));
  if (ws->reach == nullptr || ws->aff == nullptr || ws->aff_ready == nullptr ||
      ws->sym_to_bvar == nullptr || ws->sym_to_lvar == nullptr || ws->tid_to_lit == nullptr ||
      ws->tid_to_lvar == nullptr || ws->to_int_lvar == nullptr) { return false; }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    ws->sym_to_bvar[i] = WS_NONE_U32; ws->sym_to_lvar[i] = WS_NONE_U32;
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    ws->tid_to_lvar[i] = WS_NONE_U32; ws->to_int_lvar[i] = WS_NONE_U32;
  }
  return true;
}

extern \"C\" u64 sundance_lira_solve_smt2_cfg(u64 in_ptr, u64 in_len, u64 out_ptr,
                                            u64 heap_ptr, const LiraSmt2Cfg *cfg) {
  if (in_ptr == 0ULL || heap_ptr == 0ULL || cfg == nullptr) { return LIRA_UNKNOWN; }
  u8 *out_buf = reinterpret_cast<u8 *>(out_ptr);
  if (out_buf != nullptr && cfg->out_cap >= 24ULL) {
    for (u64 i = 0ULL; i < 24ULL; i = i + 1ULL) { out_buf[i] = static_cast<u8>(0u); }
  }
  if (cfg->heap_cap < 131072ULL) { return LIRA_UNKNOWN; }
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL; u64 lira_cap = cfg->heap_cap - arena_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  if (sd_bump_init(bump, heap_ptr + 64ULL, arena_cap - 64ULL) == 0u) { return LIRA_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok() ||
      !load_input_bytes(*ar, reinterpret_cast<const u8 *>(in_ptr), in_len).is_ok() ||
      !ws_init_arrays(ws, ar)) { return LIRA_UNKNOWN; }
  ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  if (!ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap), lira_cap,
                                    cfg->max_bb_depth, cfg->max_bb_nodes, cfg->max_pivots);
  if (ctx_h == 0ULL) { return LIRA_UNKNOWN; }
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
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = out_cap;
  cfg->max_loops = 4096u; cfg->max_bb_depth = 64u;
  cfg->max_bb_nodes = 4096u; cfg->max_pivots = 8192u;
  return sundance_lira_solve_smt2_cfg(in_ptr, in_len, out_ptr, heap_ptr, cfg);
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

bool ws_cpcp_push_step(SmtLiraWs *ws, u32 opc_flags, u32 concl, u32 na, const u32 *args) {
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

static bool ws_cpcp_emit_cl(SmtLiraWs *ws, u32 opc, u32 concl, const i32 *lits, u32 nl) {
  return ws_cpcp_push_step(ws, opc, concl, 0u, nullptr) &&
         ws_cpcp_add_base_cl(ws, lits, nl) && ws_add_clause(ws, lits, nl);
}
static bool ws_cpcp_cl2(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b) {
  ws->unit3[0] = a; ws->unit3[1] = b; return ws_cpcp_emit_cl(ws, opc, concl, ws->unit3, 2u);
}
static bool ws_cpcp_cl3(SmtLiraWs *ws, u32 opc, u32 concl, i32 a, i32 b, i32 c) {
  ws->unit3[0] = a; ws->unit3[1] = b; ws->unit3[2] = c;
  return ws_cpcp_emit_cl(ws, opc, concl, ws->unit3, 3u);
}
static u32 ws_mk_not_tid(SmtLiraWs *ws, u32 t) {
  auto r = arena_mk_not(*ws->arena, t);
  if (!r.is_ok()) { ws->err = 1u; return WS_NONE_U32; }
  return r.value_unchecked();
}
static u32 ws_mk_or2_tid(SmtLiraWs *ws, u32 a, u32 b) {
  auto r = arena_mk_binary(*ws->arena, NodeOp::OR, a, b, ws->arena->sid_bool);
  if (!r.is_ok()) { ws->err = 1u; return WS_NONE_U32; }
  return r.value_unchecked();
}
static u32 ws_mk_or3_tid(SmtLiraWs *ws, u32 a, u32 b, u32 c) {
  ws->u32_scr[0] = a; ws->u32_scr[1] = b; ws->u32_scr[2] = c;
  auto r = arena_mk_pooled(*ws->arena, NodeOp::OR, span<const u32>(ws->u32_scr, 3u),
                           ws->arena->sid_bool);
  if (!r.is_ok()) { ws->err = 1u; return WS_NONE_U32; }
  return r.value_unchecked();
}

static i32 ws_cpcp_pos_lit(SmtLiraWs *ws, u32 tid) {
  i32 l = ws->tid_to_lit[tid];
  if (l >= 0) { return l; }
  if (tid < ws->orig_nn && ws->not_alias_bv[tid] != WS_NONE_U32) {
    return bv_pos_lit(ws->not_alias_bv[tid]);
  }
  TermArena *ar = ws->arena; u32 inner = ws->bvars[lit_to_bv(l)].tid;
  auto f1r = arena_mk_binary(*ar, NodeOp::IMPLIES, inner, inner, ar->sid_bool);
  auto f2r = arena_mk_binary(*ar, NodeOp::IMPLIES, tid, tid, ar->sid_bool);
  if (!f1r.is_ok() || !f2r.is_ok()) { ws->err = 1u; return 0; }
  u32 f1 = f1r.value_unchecked(); u32 f2 = f2r.value_unchecked();
  u32 nf1 = ws_mk_not_tid(ws, f1); u32 nf2 = ws_mk_not_tid(ws, f2);
  u32 nnt = ws_mk_not_tid(ws, tid);
  u32 bv_f1 = ws_new_bvar(ws, f1, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 bv_f2 = ws_new_bvar(ws, f2, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 bv_nt = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (nf1 == WS_NONE_U32 || nf2 == WS_NONE_U32 || nnt == WS_NONE_U32 ||
      bv_f1 == WS_NONE_U32 || bv_f2 == WS_NONE_U32 || bv_nt == WS_NONE_U32) { return 0; }
  if (tid < ws->orig_nn) { ws->not_alias_bv[tid] = bv_nt; }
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

static i32 ws_cpcp_trans_and_or(SmtLiraWs *ws, u32 tid, bool is_and) {
  TermArena *ar = ws->arena; u32 nc = node_nch(ar, tid);
  if (nc == 1u) {
    i32 l0 = ws->tid_to_lit[node_ch(ar, tid, 0u)]; ws->tid_to_lit[tid] = l0; return l0;
  }
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32 || !ws_ensure_conf_scr(ws, nc + 2u)) { return 0; }
  if (nc + 2u > ws->cap_dfs_scr) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, nc + 2u, 4ULL);
    if (np == 0ULL) { return 0; }
    ws->dfs_scr = reinterpret_cast<u32 *>(np);
  }
  i32 v = bv_pos_lit(bv); u32 nf = ws_mk_not_tid(ws, tid);
  ws->dfs_scr[0] = is_and ? tid : nf; ws->conf_scr[0] = is_and ? v : -v;
  for (u32 i = 0u; i < nc; i = i + 1u) {
    u32 ci = node_ch(ar, tid, i); i32 lci = ws->tid_to_lit[ci];
    i32 pci = (lci == 0) ? 0 : ws_cpcp_pos_lit(ws, ci); u32 nci = ws_mk_not_tid(ws, ci);
    if (lci == 0 || pci == 0 || nci == WS_NONE_U32) { return 0; }
    if (is_and) {
      if (!ws_cpcp_cl2(ws, 0x0040u, ws_mk_or2_tid(ws, nf, ci), -v, lci)) { return 0; }
      ws->dfs_scr[1u + i] = nci; ws->conf_scr[1u + i] = -pci;
    } else {
      if (!ws_cpcp_cl2(ws, 0x0043u, ws_mk_or2_tid(ws, tid, nci), v, -pci)) { return 0; }
      ws->dfs_scr[1u + i] = ci; ws->conf_scr[1u + i] = lci;
    }
  }
  auto br = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(ws->dfs_scr, nc + 1u), ar->sid_bool);
  if (!br.is_ok() || !ws_cpcp_emit_cl(ws, is_and ? 0x0041u : 0x0042u, br.value_unchecked(),
                                      ws->conf_scr, nc + 1u)) { ws->err = 1u; return 0; }
  ws->tid_to_lit[tid] = v; return v;
}

static i32 ws_cpcp_trans_bin_ite(SmtLiraWs *ws, u32 tid, NodeOp op) {
  TermArena *ar = ws->arena; u32 p = node_ch(ar, tid, 0u); u32 q = node_ch(ar, tid, 1u);
  i32 lp = ws->tid_to_lit[p]; i32 lq = ws->tid_to_lit[q];
  i32 pp = ws_cpcp_pos_lit(ws, p); i32 pq = ws_cpcp_pos_lit(ws, q);
  if (lp == 0 || lq == 0 || pp == 0 || pq == 0) { return 0; }
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  u32 nf = ws_mk_not_tid(ws, tid); u32 np = ws_mk_not_tid(ws, p); u32 nq = ws_mk_not_tid(ws, q);
  if (bv == WS_NONE_U32 || nf == WS_NONE_U32 || np == WS_NONE_U32 || nq == WS_NONE_U32) {
    return 0;
  }
  i32 v = bv_pos_lit(bv);
  if (op == NodeOp::IMPLIES) {
    if (!ws_cpcp_cl3(ws, 0x0044u, ws_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !ws_cpcp_cl2(ws, 0x0045u, ws_mk_or2_tid(ws, tid, p), v, lp) ||
        !ws_cpcp_cl2(ws, 0x0046u, ws_mk_or2_tid(ws, tid, nq), v, -pq)) { return 0; }
  } else if (op == NodeOp::EQ) {
    if (!ws_cpcp_cl3(ws, 0x0047u, ws_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !ws_cpcp_cl3(ws, 0x0048u, ws_mk_or3_tid(ws, nf, p, nq), -v, lp, -pq) ||
        !ws_cpcp_cl3(ws, 0x0049u, ws_mk_or3_tid(ws, tid, p, q), v, lp, lq) ||
        !ws_cpcp_cl3(ws, 0x004Au, ws_mk_or3_tid(ws, tid, np, nq), v, -pp, -pq)) { return 0; }
  } else if (op == NodeOp::XOR) {
    if (!ws_cpcp_cl3(ws, 0x004Bu, ws_mk_or3_tid(ws, nf, p, q), -v, lp, lq) ||
        !ws_cpcp_cl3(ws, 0x004Cu, ws_mk_or3_tid(ws, nf, np, nq), -v, -pp, -pq) ||
        !ws_cpcp_cl3(ws, 0x004Du, ws_mk_or3_tid(ws, tid, np, q), v, -pp, lq) ||
        !ws_cpcp_cl3(ws, 0x004Eu, ws_mk_or3_tid(ws, tid, p, nq), v, lp, -pq)) { return 0; }
  } else {
    u32 e = node_ch(ar, tid, 2u); i32 le = ws->tid_to_lit[e]; i32 pe = ws_cpcp_pos_lit(ws, e);
    u32 ne = ws_mk_not_tid(ws, e);
    if (le == 0 || pe == 0 || ne == WS_NONE_U32 ||
        !ws_cpcp_cl3(ws, 0x004Fu, ws_mk_or3_tid(ws, nf, np, q), -v, -pp, lq) ||
        !ws_cpcp_cl3(ws, 0x0050u, ws_mk_or3_tid(ws, nf, p, e), -v, lp, le) ||
        !ws_cpcp_cl3(ws, 0x0051u, ws_mk_or3_tid(ws, nf, q, e), -v, lq, le) ||
        !ws_cpcp_cl3(ws, 0x0052u, ws_mk_or3_tid(ws, tid, np, nq), v, -pp, -pq) ||
        !ws_cpcp_cl3(ws, 0x0053u, ws_mk_or3_tid(ws, tid, p, ne), v, lp, -pe) ||
        !ws_cpcp_cl3(ws, 0x0054u, ws_mk_or3_tid(ws, tid, nq, ne), v, -pq, -pe)) { return 0; }
  }
  ws->tid_to_lit[tid] = v; return (ws->err == 0u) ? v : 0;
}

i32 ws_cpcp_translate_bool_node(SmtLiraWs *ws, u32 tid) {
  if (ws->tid_to_lit[tid] != 0) { return ws->tid_to_lit[tid]; }
  TermArena const *ar = ws->arena; NodeOp op = node_op(ar->nodes[tid]);
  if (op == NodeOp::NOT) {
    i32 p = ws_cpcp_pos_lit(ws, node_ch(ar, tid, 0u));
    if (p == 0) { return 0; }
    ws->tid_to_lit[tid] = -p; return -p;
  }
  if (op == NodeOp::AND || op == NodeOp::OR) {
    return ws_cpcp_trans_and_or(ws, tid, op == NodeOp::AND);
  }
  if (op == NodeOp::IMPLIES || op == NodeOp::XOR || op == NodeOp::ITE) {
    return ws_cpcp_trans_bin_ite(ws, tid, op);
  }
  if (op == NodeOp::EQ && node_nch(ar, tid) == 2u) {
    u32 c0 = node_ch(ar, tid, 0u); u32 c1 = node_ch(ar, tid, 1u);
    if (ar->nodes[c0].sort_id == ar->sid_bool) { return ws_cpcp_trans_bin_ite(ws, tid, op); }
    if (ws->aff_ready[c0] == 0u || ws->aff_ready[c1] == 0u) { return 0; }
    ws_acc_reset(ws);
    if (!ws_acc_add_aff(ws, c0, &ws->rat_one) ||
        !ws_acc_add_aff(ws, c1, &ws->rat_neg1)) { return 0; }
    u32 hp = ws_acc_commit_hyp(ws, HYP_EQ, 0, tid);
    u32 bv = (hp == WS_NONE_U32) ? WS_NONE_U32 : ws_new_bvar(ws, tid, hp, WS_NONE_U32, BV_ARITH);
    if (bv == WS_NONE_U32) { return 0; }
    if (ws->n_eq_pairs >= ws->cap_eq_pairs) {
      u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->eq_pairs),
                             &ws->cap_eq_pairs, ws->n_eq_pairs + 1u, sizeof(EqPairEnt));
      if (np == 0ULL) { return 0; }
      ws->eq_pairs = reinterpret_cast<EqPairEnt *>(np);
    }
    ws->eq_pairs[ws->n_eq_pairs].u_tid = c0; ws->eq_pairs[ws->n_eq_pairs].v_tid = c1;
    ws->eq_pairs[ws->n_eq_pairs].bv = bv; ws->n_eq_pairs = ws->n_eq_pairs + 1u;
    i32 v = bv_pos_lit(bv); ws->tid_to_lit[tid] = v; return v;
  }
  return ws_translate_bool_node(ws, tid);
}

bool ws_cpcp_emit_assertions(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    u32 root = ar->asserts[a]; ws->u32_scr[0] = a;
    if (!ws_cpcp_push_step(ws, 0x0001u, root, 1u, ws->u32_scr)) { return false; }
    if (node_op(ar->nodes[root]) == NodeOp::BOOL_FALSE) { ws->saw_top_false = 1u; }
    if (ws->cap_dfs_scr == 0u) {
      u64 p0 = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->dfs_scr), &ws->cap_dfs_scr, 4u, 4ULL);
      if (p0 == 0ULL) { return false; }
      ws->dfs_scr = reinterpret_cast<u32 *>(p0);
    }
    u32 sp = 1u; ws->dfs_scr[0] = root;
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
        for (u32 k = 0u; k < nc; k = k + 1u) {
          u32 ch = node_ch(ar, cur, k); ws->u32_scr[0] = cur; ws->u32_scr[1] = k;
          if (!ws_cpcp_push_step(ws, 0x0040u, ch, 2u, ws->u32_scr)) { return false; }
        }
        for (u32 k = nc; k > 0u; k = k - 1u) {
          ws->dfs_scr[sp] = node_ch(ar, cur, k - 1u); sp = sp + 1u;
        }
      } else {
        i32 lit = ws->tid_to_lit[cur]; ws->unit3[0] = lit;
        if (lit == 0 || !ws_add_cl1(ws, lit) || !ws_cpcp_add_base_cl(ws, ws->unit3, 1u)) {
          return false;
        }
      }
    }
  }
  return true;
}

bool ws_cpcp_record_theory_conflict(SmtLiraWs *ws, const i32 *cl_lits, u32 nc) {
  TermArena *ar = ws->arena;
  u32 n_mags = sundance_lira_get_bb_split_mags(ws->ctx_h, ws->bb_mags_scr, 128u);
  if (n_mags > 128u) { return false; }
  for (u32 i = 0u; i < n_mags; i = i + 1u) {
    u64 m = ws->bb_mags_scr[i]; bool found = false;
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
  u32 concl = WS_NONE_U32; u32 asort = 2u;
  if (nc == 0u) {
    auto fr = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
    if (!fr.is_ok()) { return false; }
    concl = fr.value_unchecked(); ws->saw_top_false = 1u;
  } else {
    if (!ws_ensure_conf_scr(ws, nc + 2u)) { return false; }
    u32 *dtids = reinterpret_cast<u32 *>(ws->conf_scr);
    for (u32 i = 0u; i < nc; i = i + 1u) {
      i32 l = cl_lits[i]; u32 atid = ws->bvars[lit_to_bv(l)].tid;
      if (atid == WS_NONE_U32 || node_nch(ar, atid) != 2u) { return false; }
      u32 cur_s = (ar->nodes[node_ch(ar, atid, 0u)].sort_id == ar->sid_real) ? 1u : 0u;
      if (asort == 2u) { asort = cur_s; } else if (asort != cur_s) { return false; }
      dtids[i] = (l > 0) ? atid : ws_mk_not_tid(ws, atid);
      if (dtids[i] == WS_NONE_U32) { return false; }
    }
    if (nc == 1u) { concl = dtids[0]; }
    else if (nc == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
    else {
      auto pr = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, nc), ar->sid_bool);
      if (!pr.is_ok()) { return false; }
      concl = pr.value_unchecked();
    }
  }
  if (concl == WS_NONE_U32) { return false; }
  u32 need_aux = ws->n_cert_aux + 65536u;
  if (need_aux > ws->cap_cert_aux) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, need_aux, 1ULL);
    if (np == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(np);
  }
  ws->step_req.prob_lits = ar->lits; ws->step_req.var_tid_map = nullptr;
  ws->step_req.aux_base_off = ws->n_cert_aux; ws->step_req.allow_ord1 = 1u;
  ws->step_req.arith_sort = asort; ws->step_req.n_prob_lits = ar->n_lits;
  u64 w = sundance_lira_emit_step_aux(ws->ctx_h, ws->cert_aux + ws->n_cert_aux,
                                      static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                      &ws->step_req, ws->step_meta6);
  if (w == 0ULL) { ws->saw_top_false = 0u; return false; }
  ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
  if (!ws_cpcp_push_step(ws, ws->step_meta6[0], concl, ws->step_meta6[1], &ws->step_meta6[2])) {
    return false;
  }
  return (nc == 0u) ? true : ws_cpcp_add_base_cl(ws, cl_lits, nc);
}

bool ws_cpcp_check_neq_model(SmtLiraWs *ws) {
  for (u32 i = 0u; i < ws->n_eq_pairs; i = i + 1u) {
    u32 bv = ws->eq_pairs[i].bv;
    if (ws->assign[bv] >= static_cast<i8>(0)) { continue; }
    u32 u = ws->eq_pairs[i].u_tid; u32 v = ws->eq_pairs[i].v_tid;
    if (!ws_eval_aff_model(ws, u, &ws->r_scr[0]) ||
        !ws_eval_aff_model(ws, v, &ws->r_scr[1])) { return false; }
    if (ws_rat_cmp(ws, &ws->r_scr[0], &ws->r_scr[1]) != 0) { continue; }
    u32 blt = ws_mk_cmp_bvar(ws, WS_NONE_U32, u, v, true);
    u32 bgt = ws_mk_cmp_bvar(ws, WS_NONE_U32, v, u, true);
    if (blt == WS_NONE_U32 || bgt == WS_NONE_U32 ||
        !ws_add_cl3(ws, bv_pos_lit(bv), bv_pos_lit(blt), bv_pos_lit(bgt))) {
      ws->err = 1u; return true;
    }
    return true;
  }
  return false;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp_out "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

static constexpr u32 LRMD_MAGIC_U32 = 0x444D524Cu;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;

static u64 ws_emit_lrmd_model(SmtLiraWs *ws, u8 *dst, u64 cap) {
  if (cap < 24ULL) { return 0ULL; }
  TermArena const *ar = ws->arena; u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN || sym_arity(sy) != 0u) { continue; }
    u32 sk = 3u;
    if (sy.ret_sort == ar->sid_bool) {
      sk = 0u; u32 bv = ws->sym_to_bvar[s];
      ws->br_scr0.num = (bv != WS_NONE_U32 && ws->assign[bv] > 0) ? BI_ONE : BI_ZERO;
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
      (verdict != LIRA_SAT && verdict != LIRA_UNSAT)) { return LIRA_UNKNOWN; }
  TermArena *ar = ws->arena; u32 false_tid = ar->tid_false;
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
    u64 c_ax = (64ULL + static_cast<u64>(ws->n_step_words) * 4ULL + 7ULL) & ~7ULL;
    u64 c_tot = (c_ax + static_cast<u64>(ws->n_cert_aux) + 7ULL) & ~7ULL;
    if (c_tot > pay_cap) { return LIRA_UNKNOWN; }
    for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { pay[z] = static_cast<u8>(0u); }
    write_u32_le(pay + 0ULL,  0x50435043u); write_u32_le(pay + 4ULL,  1u);
    write_u32_le(pay + 28ULL, ws->n_cpcp_steps); write_u32_le(pay + 32ULL, ws->n_step_words);
    write_u32_le(pay + 40ULL, 65536u); write_u32_le(pay + 44ULL, ws->n_cert_aux);
    for (u32 i = 0u; i < ws->n_step_words; i = i + 1u) {
      write_u32_le(pay + 64ULL + static_cast<u64>(i) * 4ULL, ws->step_words[i]);
    }
    for (u32 b = 0u; b < ws->n_cert_aux; b = b + 1u) { pay[c_ax + b] = ws->cert_aux[b]; }
    ws_write_scpr(out_buf, 20u | (1u << 16u), static_cast<u32>(plen),
                  static_cast<u32>(pay_off), static_cast<u32>(c_tot), ws->n_cpcp_steps);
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
  u64 clen = sundance_lira_close_cpcp_lrat(ws->heap, &ws->close_req, pay, pay_cap);
  if (clen == 0ULL) { return LIRA_UNKNOWN; }
  ws_write_scpr(out_buf, 20u | (1u << 16u), static_cast<u32>(plen),
                static_cast<u32>(pay_off), static_cast<u32>(clen), ws->n_cpcp_steps + 1u);
  return LIRA_UNSAT;
}

extern \"C\" u64 sundance_lira_solve_cpcp_cfg(u64 in_ptr, u64 in_len_and_query, u64 out_ptr,
                                              u64 heap_ptr, const LiraSmt2Cfg *cfg) {
  if (in_ptr == 0ULL || out_ptr == 0ULL || heap_ptr == 0ULL || cfg == nullptr) {
    return LIRA_UNKNOWN;
  }
  u64 raw_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 qplus1 = static_cast<u32>(in_len_and_query >> 32ULL);
  u8 *out_buf = reinterpret_cast<u8 *>(out_ptr);
  if (cfg->out_cap < 128ULL || cfg->heap_cap < 262144ULL) { return LIRA_UNKNOWN; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_buf[i] = static_cast<u8>(0u); }
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL; u64 lira_cap = cfg->heap_cap - arena_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  if (sd_bump_init(bump, heap_ptr + 64ULL, arena_cap - 64ULL) == 0u) { return LIRA_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok()) { return LIRA_UNKNOWN; }
  const u8 *src = reinterpret_cast<const u8 *>(in_ptr); bool ok = false;
  if (qplus1 == 0u) { auto r = load_input_bytes(*ar, src, raw_len); ok = r.is_ok(); }
  else { auto r = parse_smtlib2_query(*ar, src, raw_len, qplus1 - 1u); ok = r.is_ok(); }
  if (!ok || !ws_init_arrays(ws, ar)) { return LIRA_UNKNOWN; }
  ws->cpcp_mode = 1u; ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  ws->not_alias_bv = reinterpret_cast<u32 *>(
    sd_bump_zalloc(bump, static_cast<u64>(ws->orig_nn + 1u) * 4ULL, 8ULL));
  if (ws->not_alias_bv == nullptr || !ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  for (u32 i = 0u; i <= ws->orig_nn; i = i + 1u) { ws->not_alias_bv[i] = WS_NONE_U32; }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap), lira_cap,
                                    cfg->max_bb_depth, cfg->max_bb_nodes, cfg->max_pivots);
  if (ctx_h == 0ULL) { return LIRA_UNKNOWN; }
  ws->ctx_h = ctx_h; ws->pool = reinterpret_cast<BiPool *>(sundance_lira_get_pool(ctx_h));
  if (ws->pool == nullptr || !ws_translate_problem(ws)) { return LIRA_UNKNOWN; }
  if (ws->has_nl != 0u) {
    ws->nl_ok = reinterpret_cast<u8 *>(sd_bump_zalloc(bump, ws->orig_nn + 1u, 8ULL));
    ws->nl_vals = reinterpret_cast<WsRat *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->orig_nn + 1u) * sizeof(WsRat), 8ULL));
    if (ws->nl_ok == nullptr || ws->nl_vals == nullptr) { return LIRA_UNKNOWN; }
  }
  return ws_cpcp_finalize(ws, ws_solve(ws, nullptr, 0ULL), out_buf, cfg->out_cap);
}

extern \"C\" u64 sundance_lira_solve_cpcp(u64 in_ptr, u64 in_len_and_query, u64 out_ptr,
                                          u64 out_cap, u64 heap_ptr, u64 heap_cap) {
  if (heap_ptr == 0ULL || heap_cap < 262144ULL) { return LIRA_UNKNOWN; }
  LiraSmt2Cfg *cfg = reinterpret_cast<LiraSmt2Cfg *>(heap_ptr + heap_cap - 32ULL);
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = out_cap;
  cfg->max_loops = 4096u; cfg->max_bb_depth = 64u;
  cfg->max_bb_nodes = 4096u; cfg->max_pivots = 8192u;
  return sundance_lira_solve_cpcp_cfg(in_ptr, in_len_and_query, out_ptr, heap_ptr, cfg);
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.LiraSmt2`. -/
def liraSmt2Fns : List Fn :=
  lira_smt2_rat_fns ++ lira_smt2_lin_fns ++ lira_smt2_ops_fns ++
  lira_smt2_bool_fns ++ lira_smt2_nl_fns ++ lira_smt2_cpcp_fns ++
  lira_smt2_driver_fns ++ lira_smt2_cpcp_out_fns

/-- Complete end-to-end SMT-LIB2 / `CPC1` LIRA+UF+witness function list. -/
def sundanceLiraFullFns : List Fn :=
  sundanceLiraCoreFns ++
  Header.sd_header_fns ++ Arena.sd_arena_fns ++ Parser.sd_parser_fns ++
  liraSmt2Fns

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
  simp only [liraSmt2Fns, List.mem_append] at hf
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact lira_smt2_rat_fns_wf f h
  · exact lira_smt2_lin_fns_wf f h
  · exact lira_smt2_ops_fns_wf f h
  · exact lira_smt2_bool_fns_wf f h
  · exact lira_smt2_nl_fns_wf f h
  · exact lira_smt2_cpcp_fns_wf f h
  · exact lira_smt2_driver_fns_wf f h
  · exact lira_smt2_cpcp_out_fns_wf f h

theorem sundanceLiraFullMod_wf : ∀ f ∈ sundanceLiraFullMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceLiraFullMod, sundanceLiraFullFns, List.mem_append] at hf
  rcases hf with (((h | h) | h) | h) | h
  · exact sundanceLiraCoreMod_wf f h
  · exact Header.sd_header_fns_wf f h
  · exact Arena.sd_arena_fns_wf f h
  · exact Parser.sd_parser_fns_wf f h
  · exact liraSmt2Fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.LiraSmt2
