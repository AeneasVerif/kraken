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

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_uf "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

static bool ws_cpcp_emit_ack_cc(SmtLiraWs *ws, u32 idx_a, u32 idx_b,
                                const i32 *cl_lits, u32 clen) {
  TermArena *ar = ws->arena;
  SymAppEnt const &a = ws->sym_apps[idx_a]; SymAppEnt const &b = ws->sym_apps[idx_b];
  if (clen < 1u || a.n_args == 0u || !ws_ensure_aux_u32(ws, clen + 16u)) {
    ws->err = 1u; return false;
  }
  u32 *dtids = ws->aux_u32; u32 *leaves = ws->aux_u32 + clen;
  u32 *arg_idx = leaves + 6u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    i32 lk = cl_lits[k]; u32 atid = ws->bvars[lit_to_bv(lk)].tid;
    if (atid == WS_NONE_U32) { ws->err = 1u; return false; }
    dtids[k] = (lk > 0) ? atid : ws_mk_not_tid(ws, atid);
    if (dtids[k] == WS_NONE_U32) { return false; }
  }
  u32 concl = WS_NONE_U32;
  if (clen == 1u) { concl = dtids[0]; }
  else if (clen == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
  else {
    auto or_r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, clen), ar->sid_bool);
    if (!or_r.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u)) { ws->err = 1u; return false; }
    concl = or_r.value_unchecked();
  }
  if (concl == WS_NONE_U32) { return false; }
  if (a.n_args > 2u) { return ws_cpcp_assume_tautology(ws, concl, cl_lits, clen); }
  u32 n_leaves = 0u; u32 n_eqs = 0u;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
    u32 ia = WS_NONE_U32; u32 ib = WS_NONE_U32;
    for (u32 x = 0u; x < n_leaves; x = x + 1u) {
      if (leaves[x] == ua) { ia = x; }
      if (leaves[x] == ub) { ib = x; }
    }
    if (ia == WS_NONE_U32) { ia = n_leaves; leaves[n_leaves] = ua; n_leaves = n_leaves + 1u; }
    if (ub == ua) { ib = ia; } else if (ib == WS_NONE_U32) {
      ib = n_leaves; leaves[n_leaves] = ub; n_leaves = n_leaves + 1u;
    }
    arg_idx[m] = ia; arg_idx[2u + m] = ib;
    if (ua != ub) { n_eqs = n_eqs + 1u; }
  }
  u32 u_a = n_leaves; u32 u_b = n_leaves + 1u; u32 n_cc = n_leaves + 2u;
  u32 cc_off = (ws->n_cert_aux + 7u) & ~7u;
  u32 cc_len = (6u + 4u * n_cc + 2u * n_eqs) * 4u;
  u32 map_off = cc_off + cc_len;
  u32 end_off = (map_off + n_cc * 4u + 7u) & ~7u;
  if (end_off > ws->cap_cert_aux) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
                           &ws->cap_cert_aux, end_off, 1ULL);
    if (np == 0ULL) { return false; }
    ws->cert_aux = reinterpret_cast<u8 *>(np);
  }
  for (u32 z = ws->n_cert_aux; z < end_off; z = z + 1u) { ws->cert_aux[z] = static_cast<u8>(0u); }
  u8 *cp = ws->cert_aux + cc_off; u8 *mp = ws->cert_aux + map_off;
  write_u32_le(cp + 0ULL,  0x31304343u); write_u32_le(cp + 4ULL,  n_cc);
  write_u32_le(cp + 8ULL,  n_eqs);       write_u32_le(cp + 12ULL, 0u);
  write_u32_le(cp + 16ULL, u_a);         write_u32_le(cp + 20ULL, u_b);
  for (u32 u = 0u; u < n_leaves; u = u + 1u) {
    u8 *nr = cp + static_cast<u64>(6u + 4u * u) * 4ULL;
    write_u32_le(nr + 0ULL, 0u); write_u32_le(nr + 4ULL, leaves[u]);
    write_u32_le(nr + 8ULL, 0u); write_u32_le(nr + 12ULL, 0u);
    write_u32_le(mp + static_cast<u64>(u) * 4ULL, leaves[u]);
  }
  u8 *na_p = cp + static_cast<u64>(6u + 4u * u_a) * 4ULL;
  write_u32_le(na_p + 0ULL, a.n_args);   write_u32_le(na_p + 4ULL, a.sym_id);
  write_u32_le(na_p + 8ULL, arg_idx[0]);
  write_u32_le(na_p + 12ULL, (a.n_args == 2u) ? arg_idx[1] : 0u);
  write_u32_le(mp + static_cast<u64>(u_a) * 4ULL, a.tid);
  u8 *nb_p = cp + static_cast<u64>(6u + 4u * u_b) * 4ULL;
  write_u32_le(nb_p + 0ULL, b.n_args);   write_u32_le(nb_p + 4ULL, b.sym_id);
  write_u32_le(nb_p + 8ULL, arg_idx[2]);
  write_u32_le(nb_p + 12ULL, (b.n_args == 2u) ? arg_idx[3] : 0u);
  write_u32_le(mp + static_cast<u64>(u_b) * 4ULL, b.tid);
  u32 eq_pos = 6u + 4u * n_cc;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    if (arg_idx[m] != arg_idx[2u + m]) {
      write_u32_le(cp + static_cast<u64>(eq_pos) * 4ULL, arg_idx[m]);
      write_u32_le(cp + static_cast<u64>(eq_pos + 1u) * 4ULL, arg_idx[2u + m]);
      eq_pos = eq_pos + 2u;
    }
  }
  ws->n_cert_aux = end_off;
  ws->u32_scr[0] = cc_off; ws->u32_scr[1] = cc_len;
  ws->u32_scr[2] = map_off; ws->u32_scr[3] = n_cc;
  return ws_cpcp_push_step(ws, 0x0082u, concl, 4u, ws->u32_scr) &&
         ws_cpcp_add_base_cl(ws, cl_lits, clen) && ws_add_clause(ws, cl_lits, clen);
}

static int ws_sym_args_eq(SmtLiraWs *ws, SymAppEnt const &a, SymAppEnt const &b) {
  TermArena const *ar = ws->arena;
  for (u32 m = 0u; m < a.n_args; m = m + 1u) {
    u32 ua = ar->pool[a.arg_off + m]; u32 ub = ar->pool[b.arg_off + m];
    if (ua == ub) { continue; }
    u32 asid = ar->nodes[ua].sort_id;
    if (asid == ar->sid_bool) {
      i32 la = ws->tid_to_lit[ua]; i32 lb = ws->tid_to_lit[ub];
      i8 av = (la > 0) ? ws->assign[lit_to_bv(la)] : -ws->assign[lit_to_bv(la)];
      i8 bv = (lb > 0) ? ws->assign[lit_to_bv(lb)] : -ws->assign[lit_to_bv(lb)];
      if (av != bv) { return 0; }
    } else if (is_usort(ar, asid)) {
      if (ws->uterm_comp[ws->tid_to_uterm[ua]] != ws->uterm_comp[ws->tid_to_uterm[ub]]) {
        return 0;
      }
    } else {
      if (!ws_eval_aff_model(ws, ua, &ws->r_scr[2]) ||
          !ws_eval_aff_model(ws, ub, &ws->r_scr[3])) { return -1; }
      if (ws_rat_cmp(ws, &ws->r_scr[2], &ws->r_scr[3]) != 0) { return 0; }
    }
  }
  return 1;
}

static int ws_sym_ret_eq(SmtLiraWs *ws, SymAppEnt const &a, SymAppEnt const &b) {
  TermArena const *ar = ws->arena;
  u32 rsid = ar->nodes[a.tid].sort_id;
  if (rsid == ar->sid_bool) {
    i32 la = ws->tid_to_lit[a.tid]; i32 lb = ws->tid_to_lit[b.tid];
    i8 av = (la > 0) ? ws->assign[lit_to_bv(la)] : -ws->assign[lit_to_bv(la)];
    i8 bv = (lb > 0) ? ws->assign[lit_to_bv(lb)] : -ws->assign[lit_to_bv(lb)];
    return (av == bv) ? 1 : 0;
  }
  if (is_usort(ar, rsid)) {
    return (ws->uterm_comp[ws->tid_to_uterm[a.tid]] ==
            ws->uterm_comp[ws->tid_to_uterm[b.tid]]) ? 1 : 0;
  }
  if (!ws_get_model_rat(ws, ws->tid_to_lvar[a.tid], &ws->r_scr[0]) ||
      !ws_get_model_rat(ws, ws->tid_to_lvar[b.tid], &ws->r_scr[1])) {
    return -1;
  }
  return (ws_rat_cmp(ws, &ws->r_scr[0], &ws->r_scr[1]) == 0) ? 1 : 0;
}

i32 ws_mk_any_eq_lit(SmtLiraWs *ws, u32 ua, u32 ub) {
  TermArena const *ar = ws->arena;
  u32 sid = ar->nodes[ua].sort_id;
  if (sid == ar->sid_bool) {
    return (ws->cpcp_mode != 0u) ? ws_mk_cpcp_bool_eq_lit(ws, ua, ub)
                                 : ws_mk_equiv_pair(ws, ws->tid_to_lit[ua], ws->tid_to_lit[ub]);
  }
  if (is_usort(ar, sid)) {
    u32 eb = ws_mk_usort_eq_atom(ws, ua, ub, WS_NONE_U32);
    return (eb == WS_NONE_U32) ? 0 : bv_pos_lit(eb);
  }
  u32 eqb = ws_mk_arith_eq_atom(ws, ua, ub);
  return (eqb == WS_NONE_U32) ? 0 : bv_pos_lit(eqb);
}

bool ws_check_uf_congruence(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  if (ws->n_uterms > 0u) {
    bool chg = true;
    while (chg) {
      chg = false;
      for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
        SymAppEnt const &a = ws->sym_apps[i];
        if (!is_usort(ar, ar->nodes[a.tid].sort_id)) { continue; }
        u32 ca = ws->uterm_comp[ws->tid_to_uterm[a.tid]];
        for (u32 j = i + 1u; j < ws->n_sym_apps; j = j + 1u) {
          SymAppEnt const &b = ws->sym_apps[j];
          if (a.sym_id != b.sym_id || a.n_args != b.n_args) { continue; }
          u32 cb = ws->uterm_comp[ws->tid_to_uterm[b.tid]];
          if (ca == cb) { continue; }
          int aeq = ws_sym_args_eq(ws, a, b);
          if (aeq < 0) { return false; }
          if (aeq == 0) { continue; }
          bool bad = false;
          for (u32 d = 0u; d < ws->n_usort_eqs; d = d + 1u) {
            if (ws->assign[ws->usort_eqs[d].bv] >= static_cast<i8>(0)) { continue; }
            u32 du = ws->uterm_comp[ws->tid_to_uterm[ws->usort_eqs[d].u_tid]];
            u32 dv = ws->uterm_comp[ws->tid_to_uterm[ws->usort_eqs[d].v_tid]];
            if ((du == ca && dv == cb) || (du == cb && dv == ca)) { bad = true; break; }
          }
          if (!bad) {
            for (u32 u = 0u; u < ws->n_uterms; u = u + 1u) {
              if (ws->uterm_comp[u] == cb) { ws->uterm_comp[u] = ca; }
            }
            chg = true;
          }
        }
      }
    }
  }
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    SymAppEnt const &a = ws->sym_apps[i];
    for (u32 j = i + 1u; j < ws->n_sym_apps; j = j + 1u) {
      SymAppEnt const &b = ws->sym_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args) { continue; }
      bool seen = false;
      for (u32 k = 0u; k < ws->n_ack_pairs; k = k + 1u) {
        if (ws->ack_pairs[k].i == i && ws->ack_pairs[k].j == j) { seen = true; break; }
      }
      if (seen) { continue; }
      int req = ws_sym_ret_eq(ws, a, b);
      if (req < 0) { return false; }
      if (req != 0) { continue; }
      int aeq = ws_sym_args_eq(ws, a, b);
      if (aeq < 0) { return false; }
      if (aeq == 0) { continue; }
      if (ws->cpcp_mode != 0u && ws->disallow_add_assert != 0u && a.n_args > 2u) {
        ws->err = 1u; return true;
      }
      if (!ws_ensure_conf_scr(ws, a.n_args + 1u)) { ws->err = 1u; return true; }
      u32 clen = 0u;
      for (u32 m = 0u; m < a.n_args; m = m + 1u) {
        u32 ua = ws->arena->pool[a.arg_off + m]; u32 ub = ws->arena->pool[b.arg_off + m];
        if (ua == ub) { continue; }
        i32 eq = ws_mk_any_eq_lit(ws, ua, ub);
        if (eq == 0) { ws->err = 1u; return true; }
        ws->conf_scr[clen] = -eq; clen = clen + 1u;
      }
      i32 eq_r = ws_mk_any_eq_lit(ws, a.tid, b.tid);
      if (eq_r == 0) { ws->err = 1u; return true; }
      ws->conf_scr[clen] = eq_r; clen = clen + 1u;
      if (ws->cpcp_mode == 1u) {
        if (!ws_cpcp_emit_ack_cc(ws, i, j, ws->conf_scr, clen)) { ws->err = 1u; return true; }
      } else if (!ws_add_clause(ws, ws->conf_scr, clen)) {
        ws->err = 1u; return true;
      }
      if (ws->n_ack_pairs >= ws->cap_ack_pairs) {
        u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->ack_pairs),
                               &ws->cap_ack_pairs, ws->n_ack_pairs + 1u, sizeof(AckPair));
        if (np == 0ULL) { ws->err = 1u; return true; }
        ws->ack_pairs = reinterpret_cast<AckPair *>(np);
      }
      ws->ack_pairs[ws->n_ack_pairs].i = i; ws->ack_pairs[ws->n_ack_pairs].j = j;
      ws->n_ack_pairs = ws->n_ack_pairs + 1u;
      return true;
    }
  }
  return false;
}

} // namespace sundance::lira
"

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
      } else if (is_usort(ar, nd.sort_id)) {
        u32 uid = ws->sym_to_uterm[nd.a0];
        if (uid == WS_NONE_U32) { return false; }
        ws_rat_set_i64_pair(ws, &ws->nl_vals[tid], static_cast<i64>(ws->uterm_comp[uid]), 1);
        ws->nl_ok[tid] = static_cast<u8>(1u);
      } else {
        u32 lv = ws->sym_to_lvar[nd.a0];
        if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->nl_vals[tid])) { return false; }
        ws->nl_ok[tid] = static_cast<u8>(1u);
      }
    } else if (op == NodeOp::SYM_APP) {
      if (nd.sort_id == ar->sid_bool) {
        i32 l = ws->tid_to_lit[tid];
        if (l == 0) { return false; }
        i8 av = (l > 0) ? ws->assign[lit_to_bv(l)] : -ws->assign[lit_to_bv(l)];
        ws->nl_ok[tid] = static_cast<u8>((av > 0) ? 3u : 2u);
      } else if (is_usort(ar, nd.sort_id)) {
        u32 uid = ws->tid_to_uterm[tid];
        if (uid == WS_NONE_U32) { return false; }
        ws_rat_set_i64_pair(ws, &ws->nl_vals[tid], static_cast<i64>(ws->uterm_comp[uid]), 1);
        ws->nl_ok[tid] = static_cast<u8>(1u);
      } else {
        u32 lv = ws->tid_to_lvar[tid];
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
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    SymAppEnt const &a = ws->sym_apps[i];
    for (u32 j = i + 1u; j < ws->n_sym_apps; j = j + 1u) {
      SymAppEnt const &b = ws->sym_apps[j];
      if (a.sym_id != b.sym_id || a.n_args != b.n_args) { continue; }
      bool rs = (ar->nodes[a.tid].sort_id == ar->sid_bool)
                  ? (ws->nl_ok[a.tid] == ws->nl_ok[b.tid])
                  : (ws_rat_cmp(ws, &ws->nl_vals[a.tid], &ws->nl_vals[b.tid]) == 0);
      if (rs) { continue; }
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
  u32 na_scan = (ws->orig_na != 0u) ? ws->orig_na : ar->n_asserts;
  for (u32 a = 0u; a < na_scan; a = a + 1u) {
    if (ws->nl_ok[ar->asserts[a]] != static_cast<u8>(3u)) { return false; }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cdcl "
#include \"sundance_lira_smt2_ws.hpp\"

namespace sundance::lira {

static inline u32 ws_lidx(i32 l) { return (lit_to_bv(l) << 1u) | ((l < 0) ? 1u : 0u); }

static inline i8 ws_lit_val(SmtLiraWs const *ws, i32 l) {
  i8 v = ws->assign[lit_to_bv(l)];
  return (l > 0) ? v : static_cast<i8>(-v);
}

static inline void ws_bump_act(SmtLiraWs *ws, u32 bv) {
  if (bv >= ws->cap_sat) { return; }
  ws->activity[bv] = ws->activity[bv] + ws->act_inc;
  if (ws->activity[bv] > 0x3FFFFFFFu) {
    for (u32 i = 0u; i < ws->n_bvars; i = i + 1u) { ws->activity[i] = ws->activity[i] >> 12u; }
    ws->act_inc = (ws->act_inc >> 12u) + 1u;
  }
}

static bool ws_ensure_sat_cap(SmtLiraWs *ws) {
  if (ws->err != 0u) { return false; }
  u32 need = ws->n_bvars + 64u;
  if (need <= ws->cap_sat) { return true; }
  u32 oc = ws->cap_sat; u32 nc = (oc < 256u) ? 256u : oc;
  while (nc < need) { nc = nc * 2u; }
  u64 o_c = static_cast<u64>(oc); u64 n_c = static_cast<u64>(nc);
  u64 p0 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->assign), o_c, n_c);
  if (p0 == 0ULL) { ws->err = 1u; return false; }
  ws->assign = reinterpret_cast<i8 *>(p0);
  u64 p1 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->var_lvl), o_c * 4ULL, n_c * 4ULL);
  if (p1 == 0ULL) { ws->err = 1u; return false; }
  ws->var_lvl = reinterpret_cast<u32 *>(p1);
  u64 p2 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->reason), o_c * 4ULL, n_c * 4ULL);
  if (p2 == 0ULL) { ws->err = 1u; return false; }
  ws->reason = reinterpret_cast<u32 *>(p2);
  u64 p3 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->ana_seen), o_c, n_c);
  if (p3 == 0ULL) { ws->err = 1u; return false; }
  ws->ana_seen = reinterpret_cast<u8 *>(p3);
  u64 p4 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->trail), o_c * 4ULL, n_c * 4ULL);
  if (p4 == 0ULL) { ws->err = 1u; return false; }
  ws->trail = reinterpret_cast<i32 *>(p4);
  u64 p5 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->lvl_head),
                            (oc == 0u ? 0ULL : (o_c + 2ULL) * 4ULL), (n_c + 2ULL) * 4ULL);
  if (p5 == 0ULL) { ws->err = 1u; return false; }
  ws->lvl_head = reinterpret_cast<u32 *>(p5);
  u64 p6 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->saved_phase), o_c, n_c);
  if (p6 == 0ULL) { ws->err = 1u; return false; }
  ws->saved_phase = reinterpret_cast<i8 *>(p6);
  u64 p7 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->activity), o_c * 4ULL, n_c * 4ULL);
  if (p7 == 0ULL) { ws->err = 1u; return false; }
  ws->activity = reinterpret_cast<u32 *>(p7);
  u64 p8 = sd_pages_realloc(ws->heap, reinterpret_cast<u64>(ws->w_head), o_c * 8ULL, n_c * 8ULL);
  if (p8 == 0ULL) { ws->err = 1u; return false; }
  ws->w_head = reinterpret_cast<u32 *>(p8);
  for (u32 i = oc; i < nc; i = i + 1u) {
    ws->assign[i] = static_cast<i8>(0); ws->saved_phase[i] = static_cast<i8>(1);
    ws->var_lvl[i] = 0u; ws->lvl_head[i] = 0u;
    ws->ana_seen[i] = static_cast<u8>(0u); ws->reason[i] = WS_NONE_U32; ws->activity[i] = 0u;
    ws->w_head[2u * i] = WS_NONE_U32; ws->w_head[2u * i + 1u] = WS_NONE_U32;
  }
  ws->lvl_head[nc] = 0u; ws->lvl_head[nc + 1u] = 0u;
  ws->cap_sat = nc;
  return true;
}

static void ws_backtrack(SmtLiraWs *ws, u32 target_lvl) {
  if (target_lvl >= ws->cur_lvl) { return; }
  u32 stop = ws->lvl_head[target_lvl + 1u];
  while (ws->trail_len > stop) {
    ws->trail_len = ws->trail_len - 1u;
    i32 tl = ws->trail[ws->trail_len];
    u32 bv = lit_to_bv(tl);
    ws->saved_phase[bv] = (tl > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    ws->assign[bv] = static_cast<i8>(0); ws->reason[bv] = WS_NONE_U32;
  }
  if (ws->qhead > ws->trail_len) { ws->qhead = ws->trail_len; }
  if (ws->bcp_qhead > ws->trail_len) { ws->bcp_qhead = ws->trail_len; }
  ws->cur_lvl = target_lvl;
  sundance_lira_backtrack(ws->ctx_h, target_lvl);
}

static bool ws_enqueue(SmtLiraWs *ws, i32 lit, u32 ante) {
  u32 bv = lit_to_bv(lit);
  i8 want = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  if (ws->assign[bv] != static_cast<i8>(0)) { return ws->assign[bv] == want; }
  ws->assign[bv] = want; ws->saved_phase[bv] = want;
  ws->var_lvl[bv] = ws->cur_lvl; ws->reason[bv] = ante;
  ws->trail[ws->trail_len] = lit; ws->trail_len = ws->trail_len + 1u;
  return true;
}

static inline u32 ws_watch_score(SmtLiraWs const *ws, i32 l) {
  i8 v = ws_lit_val(ws, l);
  if (v > static_cast<i8>(0)) { return 0x80000000u; }
  if (v == static_cast<i8>(0)) { return 0x40000000u; }
  return ws->var_lvl[lit_to_bv(l)];
}

static u32 ws_attach_new_watches(SmtLiraWs *ws) {
  u32 need_w = 2u * ws->n_clauses + 4u;
  if (need_w > ws->cap_w_next) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->w_next), &ws->cap_w_next, need_w, 4ULL);
    if (np == 0ULL) { return 3u; }
    ws->w_next = reinterpret_cast<u32 *>(np);
  }
  while (ws->n_watched_cl < ws->n_clauses) {
    u32 ci = ws->n_watched_cl;
    u32 off = ws->clauses[ci].off; u32 rlen = ws->clauses[ci].len;
    u32 dlen = 0u; bool taut = false;
    for (u32 k = 0u; k < rlen; k = k + 1u) {
      i32 lk = ws->cl_lits[off + k]; bool dup = false;
      for (u32 p = 0u; p < dlen; p = p + 1u) {
        if (ws->cl_lits[off + p] == lk) { dup = true; }
        if (ws->cl_lits[off + p] == -lk) { taut = true; }
      }
      if (!dup) { ws->cl_lits[off + dlen] = lk; dlen = dlen + 1u; }
    }
    ws->clauses[ci].len = dlen;
    if (taut) { ws->n_watched_cl = ci + 1u; continue; }
    if (dlen == 0u) { ws->prop_conf_cl = ci; return 2u; }
    ws->n_watched_cl = ci + 1u;
    if (dlen == 1u) {
      if (ws->n_unit_cls >= ws->cap_unit_cls) {
        u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->unit_cls),
                               &ws->cap_unit_cls, ws->n_unit_cls + 1u, 4ULL);
        if (np == 0ULL) { return 3u; }
        ws->unit_cls = reinterpret_cast<u32 *>(np);
      }
      ws->unit_cls[ws->n_unit_cls] = ci; ws->n_unit_cls = ws->n_unit_cls + 1u;
      continue;
    }
    u32 b0 = 0u; u32 s0 = ws_watch_score(ws, ws->cl_lits[off]);
    for (u32 k = 1u; k < dlen; k = k + 1u) {
      u32 sk = ws_watch_score(ws, ws->cl_lits[off + k]);
      if (sk > s0) { s0 = sk; b0 = k; }
    }
    if (b0 != 0u) {
      i32 sw = ws->cl_lits[off]; ws->cl_lits[off] = ws->cl_lits[off + b0];
      ws->cl_lits[off + b0] = sw;
    }
    u32 b1 = 1u; u32 s1 = ws_watch_score(ws, ws->cl_lits[off + 1u]);
    for (u32 k = 2u; k < dlen; k = k + 1u) {
      u32 sk = ws_watch_score(ws, ws->cl_lits[off + k]);
      if (sk > s1) { s1 = sk; b1 = k; }
    }
    if (b1 != 1u) {
      i32 sw = ws->cl_lits[off + 1u]; ws->cl_lits[off + 1u] = ws->cl_lits[off + b1];
      ws->cl_lits[off + b1] = sw;
    }
    u32 l0i = ws_lidx(ws->cl_lits[off]); u32 l1i = ws_lidx(ws->cl_lits[off + 1u]);
    ws->w_next[ci << 1u] = ws->w_head[l0i]; ws->w_head[l0i] = ci << 1u;
    ws->w_next[(ci << 1u) | 1u] = ws->w_head[l1i]; ws->w_head[l1i] = (ci << 1u) | 1u;
    i8 v0 = ws_lit_val(ws, ws->cl_lits[off]); i8 v1 = ws_lit_val(ws, ws->cl_lits[off + 1u]);
    if (v0 < static_cast<i8>(0)) { ws->prop_conf_cl = ci; return 2u; }
    if (v0 == static_cast<i8>(0) && v1 < static_cast<i8>(0)) {
      if (!ws_enqueue(ws, ws->cl_lits[off], ci)) { ws->prop_conf_cl = ci; return 2u; }
    }
  }
  return 0u;
}

static u32 ws_propagate(SmtLiraWs *ws) {
  ws->prop_conf_cl = WS_NONE_U32;
  u32 ar = ws_attach_new_watches(ws);
  if (ar != 0u) { return ar; }
  for (u32 u = 0u; u < ws->n_unit_cls; u = u + 1u) {
    u32 uci = ws->unit_cls[u]; i32 ul = ws->cl_lits[ws->clauses[uci].off];
    i8 uv = ws_lit_val(ws, ul);
    if (uv < static_cast<i8>(0)) { ws->prop_conf_cl = uci; return 2u; }
    if (uv == static_cast<i8>(0)) { ws_enqueue(ws, ul, uci); }
  }
  while (ws->bcp_qhead < ws->trail_len || ws->qhead < ws->trail_len) {
    while (ws->bcp_qhead < ws->trail_len) {
      i32 flit = -ws->trail[ws->bcp_qhead]; ws->bcp_qhead = ws->bcp_qhead + 1u;
      u32 li = ws_lidx(flit);
      u32 cur = ws->w_head[li]; ws->w_head[li] = WS_NONE_U32; u32 *tail_p = &ws->w_head[li];
      while (cur != WS_NONE_U32) {
        u32 nxt = ws->w_next[cur]; u32 ci = cur >> 1u; u32 side = cur & 1u;
        u32 off = ws->clauses[ci].off; u32 len = ws->clauses[ci].len;
        i32 other = ws->cl_lits[off + (1u - side)]; i8 ov = ws_lit_val(ws, other);
        if (ov > static_cast<i8>(0)) {
          *tail_p = cur; ws->w_next[cur] = WS_NONE_U32; tail_p = &ws->w_next[cur];
          cur = nxt; continue;
        }
        u32 found_k = 0u;
        for (u32 k = 2u; k < len; k = k + 1u) {
          if (ws_lit_val(ws, ws->cl_lits[off + k]) >= static_cast<i8>(0)) { found_k = k; break; }
        }
        if (found_k != 0u) {
          i32 nl = ws->cl_lits[off + found_k];
          ws->cl_lits[off + found_k] = ws->cl_lits[off + side];
          ws->cl_lits[off + side] = nl;
          u32 nli = ws_lidx(nl); ws->w_next[cur] = ws->w_head[nli]; ws->w_head[nli] = cur;
          cur = nxt; continue;
        }
        *tail_p = cur; ws->w_next[cur] = WS_NONE_U32; tail_p = &ws->w_next[cur];
        if (ov < static_cast<i8>(0)) { *tail_p = nxt; ws->prop_conf_cl = ci; return 2u; }
        ws_enqueue(ws, other, ci);
        cur = nxt;
      }
    }
    while (ws->qhead < ws->trail_len) {
      i32 lit = ws->trail[ws->qhead]; ws->qhead = ws->qhead + 1u;
      BVarInfo const &b = ws->bvars[lit_to_bv(lit)];
      u32 hid = (lit > 0) ? b.pos_hyp : b.neg_hyp;
      if (hid != WS_NONE_U32) {
        ws->t_dirty = 1u;
        if (sundance_lira_assert_hyp(ws->ctx_h, hid) == 0u) { return 1u; }
      }
    }
  }
  return 0u;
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
      ws_bump_act(ws, bv);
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
      ws_bump_act(ws, qv);
      if (ws->var_lvl[qv] == max_lvl) { path_c = path_c + 1u; }
      else {
        if (!ws_ensure_conf_scr(ws, out_len + 1u)) { return 2u; }
        ws->conf_scr[out_len] = q; out_len = out_len + 1u;
      }
    }
  }
  ws->act_inc = ws->act_inc + (ws->act_inc >> 4u) + 1u;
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
  if (ws->cpcp_mode == 1u && !ws_cpcp_record_theory_conflict(ws, copy, nc)) {
    ws->cpcp_unprovable = 1u;
  }
  return (ws->cur_lvl == 0u) ? 1u : ws_analyze_and_learn(ws, copy, nc);
}

static i32 ws_pick_decision(SmtLiraWs *ws) {
  for (u32 pass = 0u; pass < 2u; pass = pass + 1u) {
    u32 best_bv = WS_NONE_U32; u32 best_act = 0u;
    for (u32 bv = 0u; bv < ws->n_bvars; bv = bv + 1u) {
      if (ws->assign[bv] != static_cast<i8>(0)) { continue; }
      if (pass == 0u && ws->bvars[bv].kind == BV_GUARD) { continue; }
      if (best_bv == WS_NONE_U32 || ws->activity[bv] > best_act) {
        best_bv = bv; best_act = ws->activity[bv];
      }
    }
    if (best_bv != WS_NONE_U32) {
      if (pass == 1u) { return bv_neg_lit(best_bv); }
      return (ws->saved_phase[best_bv] < static_cast<i8>(0))
               ? bv_neg_lit(best_bv) : bv_pos_lit(best_bv);
    }
  }
  return 0;
}

u64 ws_solve(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  ws->t_dirty = 1u;
  for (u32 loops = 0u; loops < ws->cfg.max_loops; loops = loops + 1u) {
    if (ws->err != 0u || !ws_ensure_sat_cap(ws)) { return LIRA_UNKNOWN; }
    u32 pr = ws_propagate(ws);
    if (pr == 3u || ws->err != 0u) { return LIRA_UNKNOWN; }
    if (pr == 1u || pr == 2u) {
      u32 res = 2u;
      if (pr == 1u) {
        if (sundance_lira_check_lira(ws->ctx_h) != LIRA_UNSAT) { return LIRA_UNKNOWN; }
        res = ws_extract_and_learn_theory(ws);
      } else {
        u32 ci = ws->prop_conf_cl;
        if (ci >= ws->n_clauses) { return LIRA_UNKNOWN; }
        res = ws_analyze_and_learn(ws, ws->cl_lits + ws->clauses[ci].off, ws->clauses[ci].len);
      }
      if (res == 1u) {
        if (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u) {
          return LIRA_UNKNOWN;
        }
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
      ws->t_dirty = 0u; u64 rc = sundance_lira_check_lra(ws->ctx_h);
      if (rc == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
      if (rc == LIRA_UNSAT) {
        if (sundance_lira_check_lira(ws->ctx_h) != LIRA_UNSAT) { return LIRA_UNKNOWN; }
        if (ws->cur_lvl == 0u) {
          if (ws->nl_incomplete != 0u) { return LIRA_UNKNOWN; }
          if (ws->cpcp_mode == 1u) { ws_extract_and_learn_theory(ws); }
          if (ws->cpcp_unprovable != 0u || ws->err != 0u) { return LIRA_UNKNOWN; }
          if (ws->cpcp_mode == 0u && out_buf != nullptr && out_cap >= 24ULL) {
            sundance_lira_emit_witness(ws->ctx_h, out_buf, out_cap, 1u);
          }
          return LIRA_UNSAT;
        }
        u32 res = ws_extract_and_learn_theory(ws);
        if (res == 1u) {
          return (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u)
                   ? LIRA_UNKNOWN : LIRA_UNSAT;
        }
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
    u64 lrc = sundance_lira_check_lira(ws->ctx_h);
    if (lrc == LIRA_UNKNOWN) { return LIRA_UNKNOWN; }
    if (lrc == LIRA_UNSAT) {
      if (ws->cur_lvl == 0u) {
        if (ws->nl_incomplete != 0u) { return LIRA_UNKNOWN; }
        if (ws->cpcp_mode == 1u) { ws_extract_and_learn_theory(ws); }
        if (ws->cpcp_unprovable != 0u || ws->err != 0u) { return LIRA_UNKNOWN; }
        if (ws->cpcp_mode == 0u && out_buf != nullptr && out_cap >= 24ULL) {
          sundance_lira_emit_witness(ws->ctx_h, out_buf, out_cap, 1u);
        }
        return LIRA_UNSAT;
      }
      u32 res = ws_extract_and_learn_theory(ws);
      if (res == 1u) {
        return (ws->nl_incomplete != 0u || ws->cpcp_unprovable != 0u || ws->err != 0u)
                 ? LIRA_UNKNOWN : LIRA_UNSAT;
      }
      if (res == 2u) { return LIRA_UNKNOWN; }
      continue;
    }
    if (ws->cpcp_mode != 0u && ws_cpcp_check_neq_model(ws)) {
      if (ws->err != 0u) { return LIRA_UNKNOWN; }
      ws_backtrack(ws, 0u); ws->t_dirty = 1u; continue;
    }
    if (ws->n_uterms > 0u && ws_check_usort_eqs(ws)) {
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

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_driver "
#include \"sundance_lira_smt2_ws.hpp\"

extern \"C\" void sundance_lira_enable_cutsat(u64 ctx_h, u32 en);

namespace sundance::lira {

bool ws_translate_problem(SmtLiraWs *ws) {
  TermArena const *ar = ws->arena;
  u32 n_scan = (ws->orig_nn != 0u) ? ws->orig_nn : ar->n_nodes;
  for (u32 tid = 0u; tid < n_scan; tid = tid + 1u) {
    if (ws->reach[tid] == static_cast<u8>(0u)) { continue; }
    u32 sid = ar->nodes[tid].sort_id;
    if (sid == ar->sid_bool) {
      i32 bl = (ws->cpcp_mode != 0u) ? ws_cpcp_translate_bool_node(ws, tid)
                                     : ws_translate_bool_node(ws, tid);
      if (bl == 0) { return false; }
    } else if (is_usort(ar, sid)) {
      if (!ws_translate_usort_node(ws, tid)) { return false; }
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

bool ws_init_arrays(SmtLiraWs *ws, TermArena *ar) {
  PageBump *b = ar->bump; ws->arena = ar; ws->heap = b->heap;
  ws_rat_zero(&ws->rat_zero);
  ws->rat_one.w0 = 1ULL; ws->rat_one.w1 = 1ULL; ws->rat_one.is_big = 0u;
  ws->rat_neg1.w0 = static_cast<u64>(-1LL); ws->rat_neg1.w1 = 1ULL; ws->rat_neg1.is_big = 0u;
  ws->act_inc = 1u;
  u32 nn = ar->n_nodes + 1u; u32 nsy = (ar->n_syms > 0u) ? ar->n_syms : 1u;
  ws->orig_nn = ar->n_nodes; ws->orig_na = ar->n_asserts;
  ws->reach = reinterpret_cast<u8 *>(sd_bump_zalloc(b, nn, 8ULL));
  ws->sym_to_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  ws->sym_to_lvar = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  ws->sym_to_uterm = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(nsy) * 4ULL, 8ULL));
  if (ws->reach == nullptr || ws->sym_to_bvar == nullptr ||
      ws->sym_to_lvar == nullptr || ws->sym_to_uterm == nullptr ||
      !ws_ensure_tid_cap(ws, nn + 16u)) { return false; }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    ws->sym_to_bvar[i] = WS_NONE_U32; ws->sym_to_lvar[i] = WS_NONE_U32;
    ws->sym_to_uterm[i] = WS_NONE_U32;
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
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL; u64 lira_cap = cfg->heap_cap - arena_cap;
  PageBump *bump = reinterpret_cast<PageBump *>(heap_ptr);
  if (sd_bump_init(bump, heap_ptr + 64ULL, arena_cap - 64ULL) == 0u) { return LIRA_UNKNOWN; }
  StrPool *sp = reinterpret_cast<StrPool *>(sd_bump_zalloc(bump, sizeof(StrPool), 8ULL));
  TermArena *ar = reinterpret_cast<TermArena *>(sd_bump_zalloc(bump, sizeof(TermArena), 8ULL));
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (sp == nullptr || ar == nullptr || ws == nullptr || !str_pool_init(*sp, bump).is_ok() ||
      !arena_init(*ar, bump, sp).is_ok() ||
      !ws_load_src_or_fe(ar, reinterpret_cast<const u8 *>(in_ptr), in_len, 0u) ||
      !ws_init_arrays(ws, ar)) { return LIRA_UNKNOWN; }
  ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  if (!ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap), lira_cap,
                                    cfg->max_bb_depth, cfg->max_bb_nodes, cfg->max_pivots);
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

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

static bool ws_cpcp_assume_disj(SmtLiraWs *ws, const i32 *lits, u32 nl) {
  if (nl == 0u || ws->disallow_add_assert != 0u) { ws->err = 1u; return false; }
  if (ws->cpcp_mode == 2u) { return ws_add_clause(ws, lits, nl); }
  if (!ws_ensure_aux_u32(ws, nl + 4u)) { ws->err = 1u; return false; }
  u32 *dtids = ws->aux_u32;
  for (u32 k = 0u; k < nl; k = k + 1u) {
    i32 lk = lits[k]; u32 atid = ws->bvars[lit_to_bv(lk)].tid;
    if (atid == WS_NONE_U32) { ws->err = 1u; return false; }
    dtids[k] = (lk > 0) ? atid : ws_mk_not_tid(ws, atid);
    if (dtids[k] == WS_NONE_U32) { return false; }
  }
  TermArena *ar = ws->arena; u32 concl = WS_NONE_U32;
  if (nl == 1u) { concl = dtids[0]; }
  else if (nl == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
  else {
    auto or_r = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, nl), ar->sid_bool);
    if (!or_r.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u)) { ws->err = 1u; return false; }
    concl = or_r.value_unchecked();
  }
  return (concl != WS_NONE_U32) && ws_cpcp_assume_tautology(ws, concl, lits, nl);
}

static i32 ws_cpcp_mk_conj_taut(SmtLiraWs *ws, u32 tid, u32 np) {
  u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
  if (bv == WS_NONE_U32 || !ws_ensure_conf_scr(ws, np + 2u)) { return 0; }
  i32 v = bv_pos_lit(bv); ws->tid_to_lit[tid] = v;
  for (u32 i = 0u; i < np; i = i + 1u) {
    ws->unit3[0] = -v; ws->unit3[1] = ws->conf_scr[i];
    if (!ws_cpcp_assume_disj(ws, ws->unit3, 2u)) { return 0; }
    ws->conf_scr[i] = -ws->conf_scr[i];
  }
  ws->conf_scr[np] = v;
  return ws_cpcp_assume_disj(ws, ws->conf_scr, np + 1u) ? v : 0;
}

static i32 ws_cpcp_trans_and_or(SmtLiraWs *ws, u32 tid, bool is_and) {
  TermArena *ar = ws->arena; u32 nc = node_nch(ar, tid);
  if (nc == 1u) {
    u32 c0 = node_ch(ar, tid, 0u);
    if (ws->disallow_add_assert == 0u) {
      i32 l0 = ws->tid_to_lit[c0];
      if (l0 == 0 || !ws_ensure_conf_scr(ws, 2u)) { return 0; }
      ws->conf_scr[0] = l0;
      return ws_cpcp_mk_conj_taut(ws, tid, 1u);
    }
    i32 l0 = ws->tid_to_lit[c0]; ws->tid_to_lit[tid] = l0; return l0;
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
  if (ws->cpcp_mode == 2u) {
    if (!ws_add_clause(ws, ws->conf_scr, nc + 1u)) { ws->err = 1u; return 0; }
  } else {
    auto br = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(ws->dfs_scr, nc + 1u), ar->sid_bool);
    if (!br.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u) ||
        !ws_cpcp_emit_cl(ws, is_and ? 0x0041u : 0x0042u, br.value_unchecked(),
                         ws->conf_scr, nc + 1u)) { ws->err = 1u; return 0; }
  }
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
  if (tid < ws->cap_tid_map && ws->tid_to_lit[tid] != 0) { return ws->tid_to_lit[tid]; }
  TermArena *ar = ws->arena;
  u32 nd_a0 = ar->nodes[tid].a0; u32 nd_a1 = ar->nodes[tid].a1;
  NodeOp op = node_op(ar->nodes[tid]); ArityCode ac = node_arity(ar->nodes[tid]);
  if (op == NodeOp::NOT) {
    i32 p = ws_cpcp_pos_lit(ws, node_ch(ar, tid, 0u));
    if (p == 0) { return 0; }
    ws->tid_to_lit[tid] = -p; return -p;
  }
  if (op == NodeOp::BOOL_TRUE || op == NodeOp::BOOL_FALSE) {
    u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
    if (bv == WS_NONE_U32) { return 0; }
    i32 v = bv_pos_lit(bv); ws->tid_to_lit[tid] = v;
    i32 ul = (op == NodeOp::BOOL_TRUE) ? v : -v;
    if (ws->disallow_add_assert != 0u) { return ws_add_cl1(ws, ul) ? v : 0; }
    ws->unit3[0] = ul;
    return ws_cpcp_assume_disj(ws, ws->unit3, 1u) ? v : 0;
  }
  if (op == NodeOp::SYM_REF) {
    u32 bv = ws->sym_to_bvar[nd_a0];
    if (bv == WS_NONE_U32) {
      bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
      if (bv == WS_NONE_U32) { return 0; }
      ws->sym_to_bvar[nd_a0] = bv;
    }
    if (ws->bvars[bv].tid != tid && ws->disallow_add_assert == 0u) {
      if (!ws_ensure_conf_scr(ws, 2u)) { return 0; }
      ws->conf_scr[0] = bv_pos_lit(bv);
      return ws_cpcp_mk_conj_taut(ws, tid, 1u);
    }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p; return p;
  }
  if (op == NodeOp::SYM_APP) {
    ws->use_ufmd = 1u; u32 base = nd_a0 + 1u; u32 na = nd_a1 - 1u;
    for (u32 i = 0u; i < na; i = i + 1u) {
      u32 ch = ar->pool[base + i]; u32 csid = ar->nodes[ch].sort_id;
      bool ok = (csid == ar->sid_bool) ? (ws->tid_to_lit[ch] != 0)
              : is_usort(ar, csid) ? (ws->tid_to_uterm[ch] != WS_NONE_U32)
                                   : (ws->aff_ready[ch] != static_cast<u8>(0u));
      if (!ok) { return 0; }
    }
    u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
    if (bv == WS_NONE_U32 || !ws_push_sym_app(ws, tid, ar->pool[nd_a0], base, na)) { return 0; }
    i32 p = bv_pos_lit(bv); ws->tid_to_lit[tid] = p; return p;
  }
  if (op == NodeOp::IS_INT) {
    if (ws->disallow_add_assert != 0u) { return 0; }
    u32 c0 = node_ch(ar, tid, 0u); u32 k = ws_get_or_mk_to_int_lvar(ws, c0);
    if (k == WS_NONE_U32) { return 0; }
    auto trr = arena_mk_unary(*ar, NodeOp::TO_REAL, ws->lvars[k].tid, ar->sid_real);
    if (!trr.is_ok()) { return 0; }
    auto ler = arena_mk_binary(*ar, NodeOp::REAL_LE, c0, trr.value_unchecked(), ar->sid_bool);
    if (!ler.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return 0; }
    u32 ble = ws_mk_cmp_bvar(ws, ler.value_unchecked(), c0, trr.value_unchecked(), false);
    if (ble == WS_NONE_U32 || !ws_ensure_conf_scr(ws, 2u)) { return 0; }
    ws->conf_scr[0] = bv_pos_lit(ble);
    return ws_cpcp_mk_conj_taut(ws, tid, 1u);
  }
  if (op == NodeOp::AND || op == NodeOp::OR) {
    return ws_cpcp_trans_and_or(ws, tid, op == NodeOp::AND);
  }
  if (op == NodeOp::IMPLIES || op == NodeOp::XOR || op == NodeOp::ITE) {
    return ws_cpcp_trans_bin_ite(ws, tid, op);
  }
  if (op == NodeOp::INT_LE || op == NodeOp::REAL_LE || op == NodeOp::INT_LT ||
      op == NodeOp::REAL_LT || op == NodeOp::INT_GE || op == NodeOp::REAL_GE ||
      op == NodeOp::INT_GT || op == NodeOp::REAL_GT) {
    bool strict = (op == NodeOp::INT_LT || op == NodeOp::REAL_LT ||
                   op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
    bool swap = (op == NodeOp::INT_GE || op == NodeOp::REAL_GE ||
                 op == NodeOp::INT_GT || op == NodeOp::REAL_GT);
    u32 nc = node_nch(ar, tid); u32 np = nc - 1u;
    if (np == 1u && ac == ArityCode::INLINE2) {
      u32 abv = ws_mk_cmp_bvar(ws, tid, node_ch(ar, tid, swap ? 1u : 0u),
                               node_ch(ar, tid, swap ? 0u : 1u), strict);
      return (abv == WS_NONE_U32) ? 0 : bv_pos_lit(abv);
    }
    if (!ws_ensure_conf_scr(ws, np + 2u)) { return 0; }
    for (u32 i = 0u; i < np; i = i + 1u) {
      u32 l = node_ch(ar, tid, swap ? (i + 1u) : i);
      u32 r = node_ch(ar, tid, swap ? i : (i + 1u));
      bool is_r = (ar->nodes[l].sort_id == ar->sid_real);
      NodeOp bop = strict ? (is_r ? NodeOp::REAL_LT : NodeOp::INT_LT)
                          : (is_r ? NodeOp::REAL_LE : NodeOp::INT_LE);
      auto pr = arena_mk_binary(*ar, bop, l, r, ar->sid_bool);
      if (!pr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return 0; }
      u32 abv = ws_mk_cmp_bvar(ws, pr.value_unchecked(), l, r, strict);
      if (abv == WS_NONE_U32) { return 0; }
      ws->conf_scr[i] = bv_pos_lit(abv);
    }
    return ws_cpcp_mk_conj_taut(ws, tid, np);
  }
  if (op == NodeOp::EQ) {
    u32 nc = node_nch(ar, tid); u32 np = nc - 1u;
    u32 c0 = node_ch(ar, tid, 0u); u32 esid = ar->nodes[c0].sort_id;
    if (np == 1u && ac == ArityCode::INLINE2) {
      u32 c1 = node_ch(ar, tid, 1u);
      if (esid == ar->sid_bool) { return ws_cpcp_trans_bin_ite(ws, tid, op); }
      u32 bv = is_usort(ar, esid) ? ws_mk_usort_eq_atom(ws, c0, c1, tid)
                                  : ws_mk_cpcp_arith_eq_bvar(ws, c0, c1, tid);
      if (bv == WS_NONE_U32) { return 0; }
      i32 v = bv_pos_lit(bv); ws->tid_to_lit[tid] = v; return v;
    }
    if (!ws_ensure_conf_scr(ws, np + 2u)) { return 0; }
    for (u32 i = 0u; i < np; i = i + 1u) {
      i32 ei = ws_mk_any_eq_lit(ws, node_ch(ar, tid, i), node_ch(ar, tid, i + 1u));
      if (ei == 0) { return 0; }
      ws->conf_scr[i] = ei;
    }
    return ws_cpcp_mk_conj_taut(ws, tid, np);
  }
  if (op == NodeOp::DISTINCT) {
    u32 nc = node_nch(ar, tid); u32 dsid = ar->nodes[node_ch(ar, tid, 0u)].sort_id;
    if (dsid == ar->sid_bool && nc >= 3u) {
      u32 bv = ws_new_bvar(ws, tid, WS_NONE_U32, WS_NONE_U32, BV_PURE);
      if (bv == WS_NONE_U32) { return 0; }
      i32 v = bv_pos_lit(bv); ws->tid_to_lit[tid] = v; ws->unit3[0] = -v;
      return ws_cpcp_assume_disj(ws, ws->unit3, 1u) ? v : 0;
    }
    u32 np = (nc * (nc - 1u)) / 2u; u32 k = 0u;
    if (!ws_ensure_conf_scr(ws, np + 2u)) { return 0; }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      for (u32 j = i + 1u; j < nc; j = j + 1u) {
        i32 eij = ws_mk_any_eq_lit(ws, node_ch(ar, tid, i), node_ch(ar, tid, j));
        if (eij == 0) { return 0; }
        ws->conf_scr[k] = -eij; k = k + 1u;
      }
    }
    return ws_cpcp_mk_conj_taut(ws, tid, np);
  }
  return 0;
}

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

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp_conf "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

static u32 ws_mk_i64_const_tid(TermArena *ar, i64 val, bool is_int) {
  bool neg = (val < 0);
  u64 mag = neg ? (0ULL - static_cast<u64>(val)) : static_cast<u64>(val);
  if (is_int) {
    auto r = arena_mk_int_u64(*ar, mag, neg);
    return r.is_ok() ? r.value_unchecked() : WS_NONE_U32;
  }
  auto r = arena_mk_real_lit(*ar, neg, mag, 1ULL);
  return r.is_ok() ? r.value_unchecked() : WS_NONE_U32;
}

static u32 ws_cpcp_try_certify_big_conf(SmtLiraWs *ws) {
  if (ws->n_big_consts == 0u || ws->disallow_add_assert != 0u) { return WS_NONE_U32; }
  u32 max_v = (ws->n_big_consts < 48u) ? ws->n_big_consts : 48u;
  u32 pad_v = (max_v + 3u) & ~1u;
  if (!ws_ensure_aux_u32(ws, pad_v + 2u * max_v + 8u)) { return WS_NONE_U32; }
  u32 *vtids = ws->aux_u32;
  i64 *weights = reinterpret_cast<i64 *>(ws->aux_u32 + pad_v);
  u32 nb = sundance_lira_get_conf_big_sum(ws->ctx_h, vtids, weights, max_v, &ws->i64_scr[0]);
  if (nb == 0u || nb > 48u) { return WS_NONE_U32; }
  TermArena *ar = ws->arena;
  u32 tsid = ar->nodes[vtids[0]].sort_id; bool is_int = (tsid == ar->sid_int);
  for (u32 j = 1u; j < nb; j = j + 1u) {
    if (ar->nodes[vtids[j]].sort_id != tsid) { return WS_NONE_U32; }
  }
  i64 ble = ws->i64_scr[0];
  u32 lhs = ws_mk_i64_const_tid(ar, ble, is_int);
  if (lhs == WS_NONE_U32) { return WS_NONE_U32; }
  u32 rhs = WS_NONE_U32;
  NodeOp mul_op = is_int ? NodeOp::INT_MUL : NodeOp::REAL_MUL;
  NodeOp add_op = is_int ? NodeOp::INT_ADD : NodeOp::REAL_ADD;
  for (u32 j = 0u; j < nb; j = j + 1u) {
    i64 cj = -weights[j]; u32 term = vtids[j];
    if (cj != 1LL) {
      u32 ct = ws_mk_i64_const_tid(ar, cj, is_int);
      if (ct == WS_NONE_U32) { return WS_NONE_U32; }
      auto mr = arena_mk_binary(*ar, mul_op, ct, vtids[j], tsid);
      if (!mr.is_ok()) { return WS_NONE_U32; }
      term = mr.value_unchecked();
    }
    if (j == 0u) { rhs = term; }
    else {
      auto sr = arena_mk_binary(*ar, add_op, rhs, term, tsid);
      if (!sr.is_ok()) { return WS_NONE_U32; }
      rhs = sr.value_unchecked();
    }
  }
  auto tr = arena_mk_binary(*ar, is_int ? NodeOp::INT_LE : NodeOp::REAL_LE,
                            lhs, rhs, ar->sid_bool);
  if (!tr.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 2u)) { return WS_NONE_U32; }
  u32 taut_tid = tr.value_unchecked();
  ws_acc_reset(ws); ws_rat_set_i64_pair(ws, &ws->acc_c, ble, 1);
  for (u32 j = 0u; j < nb; j = j + 1u) {
    u32 lv = ws->tid_to_lvar[vtids[j]];
    if (lv == WS_NONE_U32) { return WS_NONE_U32; }
    ws_rat_set_i64_pair(ws, &ws->r_scr[2], weights[j], 1);
    if (!ws_acc_add_term(ws, lv, &ws->r_scr[2])) { return WS_NONE_U32; }
  }
  u32 h_taut = ws_acc_commit_hyp(ws, HYP_LE, 0, taut_tid);
  u32 b_taut = (h_taut == WS_NONE_U32) ? WS_NONE_U32
               : ws_new_bvar(ws, taut_tid, h_taut, WS_NONE_U32, BV_ARITH);
  if (b_taut == WS_NONE_U32) { return WS_NONE_U32; }
  ws->tid_to_lit[taut_tid] = bv_pos_lit(b_taut);
  ws->unit3[0] = bv_pos_lit(b_taut);
  if (!ws_cpcp_assume_tautology(ws, taut_tid, ws->unit3, 1u) ||
      sundance_lira_subst_conf_taut(ws->ctx_h, h_taut) == 0u) { return WS_NONE_U32; }
  return b_taut;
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
        u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->cert_aux),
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
  u32 extra_bv = WS_NONE_U32;
  if (w == 0ULL && n_fn <= 1u) {
    extra_bv = ws_cpcp_try_certify_big_conf(ws);
    if (extra_bv != WS_NONE_U32) {
      u32 etid = ws->bvars[extra_bv].tid;
      u32 cur_s = (ar->nodes[node_ch(ar, etid, 0u)].sort_id == ar->sid_real) ? 1u : 0u;
      if (asort == 2u) { asort = cur_s; } else if (asort != cur_s) { asort = 1u; }
      dtids[nc] = ws_mk_not_tid(ws, etid);
      if (dtids[nc] == WS_NONE_U32) { return false; }
      u32 n2 = nc + 1u;
      if (n2 == 1u) { concl = dtids[0]; }
      else if (n2 == 2u) { concl = ws_mk_or2_tid(ws, dtids[0], dtids[1]); }
      else {
        auto pr2 = arena_mk_pooled(*ar, NodeOp::OR, span<const u32>(dtids, n2), ar->sid_bool);
        if (!pr2.is_ok() || !ws_ensure_tid_cap(ws, ar->n_nodes + 1u)) { return false; }
        concl = pr2.value_unchecked();
      }
      if (concl == WS_NONE_U32) { return false; }
      ws->step_req.prob_lits = ar->lits; ws->step_req.arith_sort = asort;
      ws->step_req.n_prob_lits = ar->n_lits;
      w = sundance_lira_emit_step_aux(ws->ctx_h, ws->cert_aux + ws->n_cert_aux,
                                      static_cast<u64>(ws->cap_cert_aux - ws->n_cert_aux),
                                      &ws->step_req, ws->step_meta6);
    }
  }
  if (w == 0ULL) {
    return ws_cpcp_record_bb_as_lfk(ws, cl_lits, dtids, nc);
  }
  ws->n_cert_aux = ws->n_cert_aux + static_cast<u32>(w);
  if (!ws_cpcp_push_step(ws, ws->step_meta6[0], concl, ws->step_meta6[1], &ws->step_meta6[2])) {
    return false;
  }
  if (extra_bv != WS_NONE_U32) {
    i32 *cl2 = ws->conf_scr + nc + 2u;
    for (u32 i = 0u; i < nc; i = i + 1u) { cl2[i] = cl_lits[i]; }
    cl2[nc] = bv_neg_lit(extra_bv);
    return ws_cpcp_add_base_cl(ws, cl2, nc + 1u);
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
    if (ws->assign[bv] >= static_cast<i8>(0)) { continue; }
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
    u32 tri_tid = ws_mk_or3_tid(ws, eq_tid, lt_tid, gt_tid);
    u32 neq_t = ws_mk_not_tid(ws, eq_tid);
    u32 nlt_t = ws_mk_not_tid(ws, lt_tid); u32 ngt_t = ws_mk_not_tid(ws, gt_tid);
    if (blt == WS_NONE_U32 || bgt == WS_NONE_U32 || tri_tid == WS_NONE_U32 ||
        neq_t == WS_NONE_U32 || nlt_t == WS_NONE_U32 || ngt_t == WS_NONE_U32) {
      ws->err = 1u; return true;
    }
    i32 leq = bv_pos_lit(bv); i32 llt = bv_pos_lit(blt); i32 lgt = bv_pos_lit(bgt);
    ws->unit3[0] = leq; ws->unit3[1] = llt; ws->unit3[2] = lgt;
    if (!ws_cpcp_assume_tautology(ws, tri_tid, ws->unit3, 3u)) { ws->err = 1u; return true; }
    ws->unit3[0] = -leq; ws->unit3[1] = -llt;
    if (!ws_cpcp_assume_tautology(ws, ws_mk_or2_tid(ws, neq_t, nlt_t), ws->unit3, 2u)) {
      ws->err = 1u; return true;
    }
    ws->unit3[0] = -leq; ws->unit3[1] = -lgt;
    if (!ws_cpcp_assume_tautology(ws, ws_mk_or2_tid(ws, neq_t, ngt_t), ws->unit3, 2u)) {
      ws->err = 1u; return true;
    }
    ws->eq_pairs[i].pad = 1u; added = added + 1u;
  }
  return added > 0u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_uf_sat "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

u32 ws_mk_rat_lit_tid(SmtLiraWs *ws, const WsRat *r, u32 sid) {
  TermArena *ar = ws->arena;
  if (r->is_big == 0u) {
    i64 n = static_cast<i64>(r->w0); bool neg = (n < 0);
    u64 mag = neg ? (0ULL - static_cast<u64>(n)) : static_cast<u64>(n);
    if (sid == ar->sid_int) {
      auto ir = arena_mk_int_u64(*ar, mag, neg);
      return ir.is_ok() ? ir.value_unchecked() : WS_NONE_U32;
    }
    auto rr = arena_mk_real_lit(*ar, neg, mag, r->w1);
    return rr.is_ok() ? rr.value_unchecked() : WS_NONE_U32;
  }
  if (!ws_rat_to_bigrat(ws, r, &ws->br_scr0)) { return WS_NONE_U32; }
  if (ws->cap_limb_scr < 512u) {
    u64 np = ws_grow_bytes(ws, reinterpret_cast<u64>(ws->limb_scr), &ws->cap_limb_scr, 512u, 8ULL);
    if (np == 0ULL) { return WS_NONE_U32; }
    ws->limb_scr = reinterpret_cast<u64 *>(np);
  }
  if (sundance_lira_unpack_rat_limbs(ws->ctx_h, &ws->br_scr0, ws->limb_scr,
                                     ws->limb_scr + 256u, 256u, ws->rat_meta3) == 0u) {
    return WS_NONE_U32;
  }
  bool neg = (ws->rat_meta3[0] != 0u); u32 nn = ws->rat_meta3[1]; u32 dn = ws->rat_meta3[2];
  if (sid == ar->sid_int) {
    auto ir = arena_mk_int_lit(*ar, neg, span<const u64>(ws->limb_scr, nn));
    return ir.is_ok() ? ir.value_unchecked() : WS_NONE_U32;
  }
  if (nn == 0u) {
    auto zr = arena_mk_real_lit(*ar, false, 0ULL, 1ULL);
    return zr.is_ok() ? zr.value_unchecked() : WS_NONE_U32;
  }
  auto rr = arena_mk_real_lit_limbs(*ar, neg, span<const u64>(ws->limb_scr, nn),
                                    span<const u64>(ws->limb_scr + 256u, dn));
  return rr.is_ok() ? rr.value_unchecked() : WS_NONE_U32;
}

static u32 ws_eval_arg_lit_tid(SmtLiraWs *ws, u32 ua, u32 t_true, u32 t_false) {
  TermArena const *ar = ws->arena; u32 sid = ar->nodes[ua].sort_id;
  if (sid == ar->sid_bool) {
    if (ws->has_nl != 0u) { return (ws->nl_ok[ua] == static_cast<u8>(3u)) ? t_true : t_false; }
    i32 la = ws->tid_to_lit[ua];
    if (la == 0) { return WS_NONE_U32; }
    i8 av = ws->assign[lit_to_bv(la)];
    return ((la > 0) ? (av > 0) : (av < 0)) ? t_true : t_false;
  }
  if (ws->has_nl != 0u) { return ws_mk_rat_lit_tid(ws, &ws->nl_vals[ua], sid); }
  if (!ws_eval_aff_model(ws, ua, &ws->r_scr[4])) { return WS_NONE_U32; }
  return ws_mk_rat_lit_tid(ws, &ws->r_scr[4], sid);
}

bool ws_eval_arg_bigrat(SmtLiraWs *ws, u32 ua, u32 *out_sk) {
  TermArena const *ar = ws->arena; u32 sid = ar->nodes[ua].sort_id;
  if (sid == ar->sid_bool) {
    *out_sk = 0u;
    bool bval = false;
    if (ws->has_nl != 0u) { bval = (ws->nl_ok[ua] == static_cast<u8>(3u)); }
    else {
      i32 la = ws->tid_to_lit[ua];
      if (la == 0) { return false; }
      i8 av = ws->assign[lit_to_bv(la)];
      bval = (la > 0) ? (av > 0) : (av < 0);
    }
    ws->br_scr0.num = bval ? BI_ONE : BI_ZERO; ws->br_scr0.den = BI_ONE;
    return true;
  }
  *out_sk = (sid == ar->sid_int) ? 1u : 2u;
  if (ws->has_nl != 0u) { return ws_rat_to_bigrat(ws, &ws->nl_vals[ua], &ws->br_scr0); }
  return ws_eval_aff_model(ws, ua, &ws->r_scr[4]) &&
         ws_rat_to_bigrat(ws, &ws->r_scr[4], &ws->br_scr0);
}

bool ws_materialize_uf_sat_prob(SmtLiraWs *ws) {
  TermArena *ar = ws->arena;
  auto tr_r = arena_mk_const0(*ar, NodeOp::BOOL_TRUE, ar->sid_bool);
  auto fa_r = arena_mk_const0(*ar, NodeOp::BOOL_FALSE, ar->sid_bool);
  if (!tr_r.is_ok() || !fa_r.is_ok()) { return false; }
  u32 t_true = tr_r.value_unchecked(); u32 t_false = fa_r.value_unchecked();
  u32 n_cur = ar->n_nodes; u32 tot_args = 0u; u32 max_ch = 8u;
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    tot_args = tot_args + ws->sym_apps[i].n_args;
    if (ws->sym_apps[i].n_args > max_ch) { max_ch = ws->sym_apps[i].n_args; }
  }
  for (u32 tid = 0u; tid < n_cur; tid = tid + 1u) {
    u32 nc = node_nch(ar, tid); if (nc > max_ch) { max_ch = nc; }
  }
  u32 need_w = (n_cur + 1u) + 2u * (ws->n_sym_apps + 1u) + (tot_args + 1u) + (max_ch + 4u);
  if (!ws_ensure_aux_u32(ws, need_w)) { return false; }
  u32 *map_tid = ws->aux_u32; u32 *app_res = map_tid + n_cur + 1u;
  u32 *app_aoff = app_res + ws->n_sym_apps + 1u; u32 *app_alit = app_aoff + ws->n_sym_apps + 1u;
  u32 *ch_scr = app_alit + tot_args + 1u; u32 cur_aoff = 0u;
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    SymAppEnt const &a = ws->sym_apps[i]; u32 lv = ws->tid_to_lvar[a.tid];
    if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->r_scr[4])) { return false; }
    app_res[i] = ws_mk_rat_lit_tid(ws, &ws->r_scr[4], ar->nodes[a.tid].sort_id);
    if (app_res[i] == WS_NONE_U32) { return false; }
    app_aoff[i] = cur_aoff;
    for (u32 m = 0u; m < a.n_args; m = m + 1u) {
      app_alit[cur_aoff + m] = ws_eval_arg_lit_tid(ws, ar->pool[a.arg_off + m], t_true, t_false);
      if (app_alit[cur_aoff + m] == WS_NONE_U32) { return false; }
    }
    cur_aoff = cur_aoff + a.n_args;
  }
  for (u32 tid = 0u; tid < n_cur; tid = tid + 1u) {
    map_tid[tid] = tid;
    if (tid < ws->orig_nn && ws->reach[tid] == static_cast<u8>(0u)) { continue; }
    u32 nd_a0 = ar->nodes[tid].a0; u32 nd_a1 = ar->nodes[tid].a1;
    u32 nd_sid = ar->nodes[tid].sort_id;
    NodeOp op = node_op(ar->nodes[tid]); ArityCode ac = node_arity(ar->nodes[tid]);
    if (op == NodeOp::SYM_APP) {
      u32 sym_id = ar->pool[nd_a0]; u32 na = nd_a1 - 1u;
      for (u32 m = 0u; m < na; m = m + 1u) { ch_scr[m] = map_tid[ar->pool[nd_a0 + 1u + m]]; }
      u32 last_i = WS_NONE_U32;
      for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
        if (ws->sym_apps[i].sym_id == sym_id && ws->sym_apps[i].n_args == na) { last_i = i; }
      }
      u32 cur_v = (last_i != WS_NONE_U32) ? app_res[last_i]
                                          : ws_mk_rat_lit_tid(ws, &ws->rat_zero, nd_sid);
      if (cur_v == WS_NONE_U32) { return false; }
      u32 k = (last_i != WS_NONE_U32) ? last_i : 0u;
      while (k > 0u) {
        k = k - 1u;
        if (ws->sym_apps[k].sym_id != sym_id || ws->sym_apps[k].n_args != na) { continue; }
        bool dup = false;
        for (u32 p = k + 1u; p <= last_i; p = p + 1u) {
          if (ws->sym_apps[p].sym_id != sym_id || ws->sym_apps[p].n_args != na) { continue; }
          bool same = true;
          for (u32 m = 0u; m < na; m = m + 1u) {
            if (app_alit[app_aoff[k] + m] != app_alit[app_aoff[p] + m]) { same = false; break; }
          }
          if (same) { dup = true; break; }
        }
        if (dup) { continue; }
        u32 cond = WS_NONE_U32;
        for (u32 m = 0u; m < na; m = m + 1u) {
          auto er = arena_mk_binary(*ar, NodeOp::EQ, ch_scr[m],
                                    app_alit[app_aoff[k] + m], ar->sid_bool);
          if (!er.is_ok()) { return false; }
          if (m == 0u) { cond = er.value_unchecked(); }
          else {
            auto ar2 = arena_mk_binary(*ar, NodeOp::AND, cond,
                                       er.value_unchecked(), ar->sid_bool);
            if (!ar2.is_ok()) { return false; }
            cond = ar2.value_unchecked();
          }
        }
        auto ir = arena_mk_ite(*ar, cond, app_res[k], cur_v);
        if (!ir.is_ok()) { return false; }
        cur_v = ir.value_unchecked();
      }
      map_tid[tid] = cur_v;
    } else if (ac == ArityCode::INLINE1) {
      u32 mc0 = map_tid[nd_a0];
      if (mc0 != nd_a0) {
        auto r1 = arena_mk_unary(*ar, op, mc0, nd_sid);
        if (!r1.is_ok()) { return false; }
        map_tid[tid] = r1.value_unchecked();
      }
    } else if (ac == ArityCode::INLINE2) {
      u32 mc0 = map_tid[nd_a0]; u32 mc1 = map_tid[nd_a1];
      if (mc0 != nd_a0 || mc1 != nd_a1) {
        auto r2 = arena_mk_binary(*ar, op, mc0, mc1, nd_sid);
        if (!r2.is_ok()) { return false; }
        map_tid[tid] = r2.value_unchecked();
      }
    } else if (ac == ArityCode::POOLED) {
      u32 nc = nd_a1; bool chg = false;
      for (u32 k = 0u; k < nc; k = k + 1u) {
        u32 oc = ar->pool[nd_a0 + k]; u32 mc = map_tid[oc];
        ch_scr[k] = mc; if (mc != oc) { chg = true; }
      }
      if (chg) {
        auto rp = arena_mk_pooled(*ar, op, span<const u32>(ch_scr, nc), nd_sid);
        if (!rp.is_ok()) { return false; }
        map_tid[tid] = rp.value_unchecked();
      }
    }
  }
  for (u32 a = 0u; a < ar->n_asserts; a = a + 1u) {
    if (ar->asserts[a] < n_cur) { ar->asserts[a] = map_tid[ar->asserts[a]]; }
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_ufmd_out "
#include \"sundance_lira_smt2_ws.hpp\"
namespace sundance::lira {

static constexpr u32 UFMD_MAGIC_OUT = 0x444D4655u;
static constexpr u32 SCPR_MAGIC_OUT = 0x52504353u;

struct UfmdEmitCtx {
  WsRat *dom_rats;
  u32 *dom_sids, *lit_tids, *sym_eids, *app_vals, *app_voff;
  u32 n_dr;
};

static u32 ws_intern_dom_rat(SmtLiraWs *ws, UfmdEmitCtx *uc, const WsRat *r, u32 sid) {
  TermArena const *ar = ws->arena;
  for (u32 j = 0u; j < uc->n_dr; j = j + 1u) {
    if (ws_rat_cmp(ws, &uc->dom_rats[j], r) == 0) { return j; }
  }
  u32 idx = uc->n_dr; uc->n_dr = idx + 1u;
  ws_rat_copy(&uc->dom_rats[idx], r);
  uc->dom_sids[idx] = (sid == ar->sid_real || !ws_rat_is_int(r)) ? ar->sid_real : ar->sid_int;
  return idx;
}

static bool ws_eval_term_dom(SmtLiraWs *ws, UfmdEmitCtx *uc, u32 tid, u32 *out_v) {
  TermArena const *ar = ws->arena; u32 sid = ar->nodes[tid].sort_id;
  if (sid == ar->sid_bool) {
    if (ws->has_nl != 0u) { *out_v = (ws->nl_ok[tid] == 3u) ? 1u : 0u; return true; }
    i32 l = ws->tid_to_lit[tid];
    if (l == 0) { return false; }
    i8 av = ws->assign[lit_to_bv(l)];
    *out_v = ((l > 0) ? (av > 0) : (av < 0)) ? 1u : 0u;
    return true;
  }
  if (is_usort(ar, sid)) {
    u32 uid = ws->tid_to_uterm[tid];
    if (uid == WS_NONE_U32) { return false; }
    *out_v = 0x10000000u + ws->uterm_comp[uid];
    return true;
  }
  if (ws->has_nl != 0u) {
    ws_rat_copy(&ws->r_scr[4], &ws->nl_vals[tid]);
  } else if (!ws_eval_aff_model(ws, tid, &ws->r_scr[4])) {
    return false;
  }
  *out_v = ws_intern_dom_rat(ws, uc, &ws->r_scr[4], sid);
  return ws->err == 0u;
}

static u64 ws_serialize_shifted_prob(SmtLiraWs *ws, const u32 *lit_tids, u32 k_pre,
                                     u8 *dst, u64 cap) {
  TermArena const *ar = ws->arena;
  u32 ns = ar->n_sorts; u32 nsy = ar->n_syms;
  u32 onn = ws->orig_nn; u32 ona = ws->orig_na; u32 base_np = ar->n_pool;
  u32 extra_np = 0u;
  for (u32 i = 0u; i < onn; i = i + 1u) {
    ArityCode ac = node_arity(ar->nodes[i]);
    if (ac == ArityCode::POOLED || ac == ArityCode::SYM_APP) { extra_np += ar->nodes[i].a1; }
  }
  u32 nn_out = k_pre + onn; u32 np_out = base_np + extra_np; u32 nl_out = ar->n_lits;
  u64 tot = 64ULL + static_cast<u64>(ns + nsy + nn_out) * 16ULL +
            ((static_cast<u64>(np_out) * 4ULL + 7ULL) & ~7ULL) +
            static_cast<u64>(nl_out) * 8ULL +
            ((static_cast<u64>(ona) * 4ULL + 7ULL) & ~7ULL);
  if (tot > cap || tot > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < 64ULL; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
  write_u32_le(dst + 0ULL,  CPC_PROB_MAGIC); write_u32_le(dst + 4ULL,  CPC_WIRE_VERSION);
  write_u32_le(dst + 8ULL,  ns);             write_u32_le(dst + 12ULL, nsy);
  write_u32_le(dst + 16ULL, nn_out);         write_u32_le(dst + 20ULL, np_out);
  write_u32_le(dst + 24ULL, nl_out);         write_u32_le(dst + 28ULL, ona);
  write_u32_le(dst + 40ULL, static_cast<u32>(tot));
  u64 off = 64ULL;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    write_u32_le(dst + off + 0ULL, ar->sorts[i].self);
    write_u32_le(dst + off + 4ULL, ar->sorts[i].kind);
    write_u32_le(dst + off + 8ULL, ar->sorts[i].a);
    write_u32_le(dst + off + 12ULL, ar->sorts[i].b);
    off = off + 16ULL;
  }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    write_u32_le(dst + off + 0ULL, ar->syms[i].self);
    write_u32_le(dst + off + 4ULL, ar->syms[i].kind_arity);
    write_u32_le(dst + off + 8ULL, ar->syms[i].ret_sort);
    write_u32_le(dst + off + 12ULL, ar->syms[i].pool_off);
    off = off + 16ULL;
  }
  for (u32 j = 0u; j < k_pre; j = j + 1u) {
    NodeRec const &ln = ar->nodes[lit_tids[j]];
    write_u32_le(dst + off + 0ULL, ln.a0);    write_u32_le(dst + off + 4ULL, ln.a1);
    write_u32_le(dst + off + 8ULL, ln.op_ar); write_u32_le(dst + off + 12ULL, ln.sort_id);
    off = off + 16ULL;
  }
  u32 cur_np = base_np;
  for (u32 i = 0u; i < onn; i = i + 1u) {
    NodeRec const &nd = ar->nodes[i]; ArityCode ac = node_arity(nd);
    u32 a0 = nd.a0; u32 a1 = nd.a1;
    if (ac == ArityCode::INLINE1) { a0 = a0 + k_pre; }
    else if (ac == ArityCode::INLINE2) { a0 = a0 + k_pre; a1 = a1 + k_pre; }
    else if (ac == ArityCode::POOLED || ac == ArityCode::SYM_APP) {
      a0 = cur_np; cur_np = cur_np + a1;
    }
    write_u32_le(dst + off + 0ULL, a0);       write_u32_le(dst + off + 4ULL, a1);
    write_u32_le(dst + off + 8ULL, nd.op_ar); write_u32_le(dst + off + 12ULL, nd.sort_id);
    off = off + 16ULL;
  }
  for (u32 p = 0u; p < base_np; p = p + 1u) {
    write_u32_le(dst + off, ar->pool[p]); off = off + 4ULL;
  }
  for (u32 i = 0u; i < onn; i = i + 1u) {
    NodeRec const &nd = ar->nodes[i]; ArityCode ac = node_arity(nd);
    if (ac == ArityCode::POOLED) {
      for (u32 c = 0u; c < nd.a1; c = c + 1u) {
        write_u32_le(dst + off, ar->pool[nd.a0 + c] + k_pre); off = off + 4ULL;
      }
    } else if (ac == ArityCode::SYM_APP) {
      write_u32_le(dst + off, ar->pool[nd.a0]); off = off + 4ULL;
      for (u32 c = 1u; c < nd.a1; c = c + 1u) {
        write_u32_le(dst + off, ar->pool[nd.a0 + c] + k_pre); off = off + 4ULL;
      }
    }
  }
  if ((np_out & 1u) != 0u) { write_u32_le(dst + off, 0u); off = off + 4ULL; }
  for (u32 l = 0u; l < nl_out; l = l + 1u) {
    write_u64_le(dst + off, ar->lits[l]); off = off + 8ULL;
  }
  for (u32 a = 0u; a < ona; a = a + 1u) {
    write_u32_le(dst + off, ar->asserts[a] + k_pre); off = off + 4ULL;
  }
  if ((ona & 1u) != 0u) { write_u32_le(dst + off, 0u); off = off + 4ULL; }
  return off;
}

static u64 ws_write_ufmd_bytes(SmtLiraWs *ws, const UfmdEmitCtx *uc, u8 *dst, u64 cap) {
  if (cap < 24ULL) { return 0ULL; }
  TermArena const *ar = ws->arena;
  u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 j = 0u; j < uc->n_dr; j = j + 1u) {
    if (pos + 16ULL > cap) { return 0ULL; }
    write_u32_le(dst + pos + 0ULL, j); write_u32_le(dst + pos + 4ULL, 4u);
    write_u32_le(dst + pos + 8ULL, j); write_u32_le(dst + pos + 12ULL, uc->dom_sids[j]);
    pos = pos + 16ULL; n_ent = n_ent + 1u;
  }
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN || sym_arity(sy) > 0u) { continue; }
    if (pos + 16ULL > cap) { return 0ULL; }
    if (sy.ret_sort == ar->sid_bool) {
      u32 bv = ws->sym_to_bvar[s];
      u32 bval = (bv != WS_NONE_U32 && ws->assign[bv] > 0) ? 1u : 0u;
      write_u32_le(dst + pos + 0ULL, s);    write_u32_le(dst + pos + 4ULL, 0u);
      write_u32_le(dst + pos + 8ULL, bval); write_u32_le(dst + pos + 12ULL, 0u);
    } else if (is_usort(ar, sy.ret_sort)) {
      u32 uid = ws->sym_to_uterm[s];
      u32 ueid = 0x10000000u + ((uid != WS_NONE_U32) ? ws->uterm_comp[uid] : (ws->n_uterms + s));
      write_u32_le(dst + pos + 0ULL, s);    write_u32_le(dst + pos + 4ULL, 1u);
      write_u32_le(dst + pos + 8ULL, ueid); write_u32_le(dst + pos + 12ULL, sy.ret_sort);
    } else {
      write_u32_le(dst + pos + 0ULL, s);             write_u32_le(dst + pos + 4ULL, 1u);
      write_u32_le(dst + pos + 8ULL, uc->sym_eids[s]);
      write_u32_le(dst + pos + 12ULL, sy.ret_sort);
    }
    pos = pos + 16ULL; n_ent = n_ent + 1u;
  }
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s]; u32 ar_n = sym_arity(sy);
    if (sym_kind(sy) != SymKind::FUN || ar_n == 0u) { continue; }
    u32 nrows = 0u;
    for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
      if (ws->sym_apps[i].sym_id != s || ws->sym_apps[i].n_args != ar_n) { continue; }
      bool dup = false; u32 oi = uc->app_voff[i];
      for (u32 p = 0u; p < i; p = p + 1u) {
        if (ws->sym_apps[p].sym_id != s || ws->sym_apps[p].n_args != ar_n) { continue; }
        bool same = true; u32 op = uc->app_voff[p];
        for (u32 c = 0u; c < ar_n; c = c + 1u) {
          if (uc->app_vals[oi + c] != uc->app_vals[op + c]) { same = false; break; }
        }
        if (same) { dup = true; break; }
      }
      if (!dup) { nrows = nrows + 1u; }
    }
    if (nrows == 0u) { continue; }
    if (nrows > 0xFFFFu) { return 0ULL; }
    u64 rbytes = static_cast<u64>(nrows) * static_cast<u64>(ar_n + 1u) * 4ULL;
    u64 abytes = (rbytes + 7ULL) & ~7ULL;
    if (pos + 16ULL + abytes > cap) { return 0ULL; }
    write_u32_le(dst + pos + 0ULL, s);
    write_u32_le(dst + pos + 4ULL, 2u);
    write_u32_le(dst + pos + 8ULL, ar_n | (nrows << 16u));
    write_u32_le(dst + pos + 12ULL, sy.ret_sort);
    pos = pos + 16ULL; u64 rstart = pos;
    for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
      if (ws->sym_apps[i].sym_id != s || ws->sym_apps[i].n_args != ar_n) { continue; }
      bool dup = false; u32 oi = uc->app_voff[i];
      for (u32 p = 0u; p < i; p = p + 1u) {
        if (ws->sym_apps[p].sym_id != s || ws->sym_apps[p].n_args != ar_n) { continue; }
        bool same = true; u32 op = uc->app_voff[p];
        for (u32 c = 0u; c < ar_n; c = c + 1u) {
          if (uc->app_vals[oi + c] != uc->app_vals[op + c]) { same = false; break; }
        }
        if (same) { dup = true; break; }
      }
      if (dup) { continue; }
      for (u32 c = 0u; c <= ar_n; c = c + 1u) {
        write_u32_le(dst + pos, uc->app_vals[oi + c]); pos = pos + 4ULL;
      }
    }
    for (u64 z = pos; z < rstart + abytes; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
    pos = rstart + abytes; n_ent = n_ent + 1u;
  }
  u64 tot = (pos + 7ULL) & ~7ULL;
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
  write_u32_le(dst + 0ULL, UFMD_MAGIC_OUT); write_u32_le(dst + 4ULL, 1u);
  write_u32_le(dst + 8ULL, n_ent);          write_u32_le(dst + 12ULL, static_cast<u32>(tot));
  return tot;
}

u64 ws_emit_ufmd_sat_scpr(SmtLiraWs *ws, u8 *out_buf, u64 out_cap) {
  TermArena *ar = ws->arena; PageBump *b = ar->bump;
  u32 tot_av = 0u;
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) { tot_av += ws->sym_apps[i].n_args + 1u; }
  u32 max_r = ar->n_syms + tot_av + 4u;
  UfmdEmitCtx *uc = reinterpret_cast<UfmdEmitCtx *>(sd_bump_zalloc(b, sizeof(UfmdEmitCtx), 8ULL));
  if (uc == nullptr) { return LIRA_UNKNOWN; }
  uc->dom_rats = reinterpret_cast<WsRat *>(
    sd_bump_zalloc(b, static_cast<u64>(max_r) * sizeof(WsRat), 8ULL));
  uc->dom_sids = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(max_r) * 4ULL, 8ULL));
  uc->lit_tids = reinterpret_cast<u32 *>(sd_bump_zalloc(b, static_cast<u64>(max_r) * 4ULL, 8ULL));
  uc->sym_eids = reinterpret_cast<u32 *>(
    sd_bump_zalloc(b, static_cast<u64>(ar->n_syms + 1u) * 4ULL, 8ULL));
  uc->app_vals = reinterpret_cast<u32 *>(
    sd_bump_zalloc(b, static_cast<u64>(tot_av + 1u) * 4ULL, 8ULL));
  uc->app_voff = reinterpret_cast<u32 *>(
    sd_bump_zalloc(b, static_cast<u64>(ws->n_sym_apps + 1u) * 4ULL, 8ULL));
  if (uc->dom_rats == nullptr || uc->dom_sids == nullptr || uc->lit_tids == nullptr ||
      uc->sym_eids == nullptr || uc->app_vals == nullptr || uc->app_voff == nullptr) {
    return LIRA_UNKNOWN;
  }
  ws_rat_copy(&uc->dom_rats[0], &ws->rat_zero);
  uc->dom_sids[0] = ar->sid_int; uc->n_dr = 1u;
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN || sym_arity(sy) > 0u || !is_arith_sort(ar, sy.ret_sort)) {
      continue;
    }
    u32 lv = ws->sym_to_lvar[s];
    if (lv != WS_NONE_U32) {
      if (!ws_get_model_rat(ws, lv, &ws->r_scr[4])) { return LIRA_UNKNOWN; }
    } else { ws_rat_zero(&ws->r_scr[4]); }
    uc->sym_eids[s] = ws_intern_dom_rat(ws, uc, &ws->r_scr[4], sy.ret_sort);
  }
  u32 vpos = 0u;
  for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
    SymAppEnt const &a = ws->sym_apps[i]; uc->app_voff[i] = vpos;
    for (u32 m = 0u; m < a.n_args; m = m + 1u) {
      if (!ws_eval_term_dom(ws, uc, ar->pool[a.arg_off + m], &uc->app_vals[vpos + m])) {
        return LIRA_UNKNOWN;
      }
    }
    u32 rsid = ar->nodes[a.tid].sort_id;
    if (rsid == ar->sid_bool || is_usort(ar, rsid)) {
      if (!ws_eval_term_dom(ws, uc, a.tid, &uc->app_vals[vpos + a.n_args])) {
        return LIRA_UNKNOWN;
      }
    } else {
      u32 lv = ws->tid_to_lvar[a.tid];
      if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->r_scr[4])) { return LIRA_UNKNOWN; }
      uc->app_vals[vpos + a.n_args] = ws_intern_dom_rat(ws, uc, &ws->r_scr[4], rsid);
    }
    vpos = vpos + a.n_args + 1u;
  }
  for (u32 j = 0u; j < uc->n_dr; j = j + 1u) {
    uc->lit_tids[j] = ws_mk_rat_lit_tid(ws, &uc->dom_rats[j], uc->dom_sids[j]);
    if (uc->lit_tids[j] == WS_NONE_U32) { return LIRA_UNKNOWN; }
  }
  u64 plen = ws_serialize_shifted_prob(ws, uc->lit_tids, uc->n_dr,
                                       out_buf + 32ULL, out_cap - 32ULL);
  u64 pay_off = (32ULL + plen + 7ULL) & ~7ULL;
  if (plen == 0ULL || pay_off >= out_cap) { return LIRA_UNKNOWN; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { out_buf[z] = static_cast<u8>(0u); }
  u64 mlen = ws_write_ufmd_bytes(ws, uc, out_buf + pay_off, out_cap - pay_off);
  if (mlen == 0ULL) { return LIRA_UNKNOWN; }
  write_u32_le(out_buf + 0ULL, SCPR_MAGIC_OUT); write_u32_le(out_buf + 4ULL, 10u);
  write_u32_le(out_buf + 8ULL, 32u); write_u32_le(out_buf + 12ULL, static_cast<u32>(plen));
  write_u32_le(out_buf + 16ULL, static_cast<u32>(pay_off));
  write_u32_le(out_buf + 20ULL, static_cast<u32>(mlen));
  write_u32_le(out_buf + 24ULL, 0u);             write_u32_le(out_buf + 28ULL, 0u);
  return LIRA_SAT;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) lira_smt2_cpcp_out "
#include \"sundance_lira_smt2_ws.hpp\"
extern \"C\" void sundance_lira_enable_cutsat(u64 ctx_h, u32 en);
namespace sundance::lira {

u64 ws_emit_ufmd_sat_scpr(SmtLiraWs *ws, u8 *out_buf, u64 out_cap);

static constexpr u32 LRMD_MAGIC_U32 = 0x444D524Cu;
static constexpr u32 UFT1_MAGIC_U32 = 0x31544655u;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u;

static u64 ws_emit_lrmd_model(SmtLiraWs *ws, u8 *dst, u64 cap) {
  if (cap < 24ULL) { return 0ULL; }
  TermArena const *ar = ws->arena; u64 pos = 16ULL; u32 n_ent = 0u; u32 n_uf = 0u;
  for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
    SymRec const &sy = ar->syms[s];
    if (sym_kind(sy) != SymKind::FUN) { continue; }
    if (sym_arity(sy) > 0u) {
      for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
        if (ws->sym_apps[i].sym_id == s) { n_uf = n_uf + 1u; break; }
      }
      continue;
    }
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
  if (n_uf > 0u) {
    u64 apos = (pos + 7ULL) & ~7ULL;
    if (apos + 8ULL > cap) { return 0ULL; }
    for (u64 z = pos; z < apos; z = z + 1ULL) { dst[z] = static_cast<u8>(0u); }
    write_u32_le(dst + apos, UFT1_MAGIC_U32); write_u32_le(dst + apos + 4ULL, n_uf);
    pos = apos + 8ULL;
    for (u32 s = 0u; s < ar->n_syms; s = s + 1u) {
      SymRec const &sy = ar->syms[s]; u32 ar_n = sym_arity(sy);
      if (sym_kind(sy) != SymKind::FUN || ar_n == 0u) { continue; }
      u32 n_rows = 0u;
      for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
        if (ws->sym_apps[i].sym_id == s && ws->sym_apps[i].n_args == ar_n) {
          n_rows = n_rows + 1u;
        }
      }
      if (n_rows == 0u) { continue; }
      u32 rsk = (sy.ret_sort == ar->sid_int) ? 1u : 2u;
      if (pos + 16ULL > cap) { return 0ULL; }
      write_u32_le(dst + pos + 0ULL, s);    write_u32_le(dst + pos + 4ULL, ar_n);
      write_u32_le(dst + pos + 8ULL, rsk);  write_u32_le(dst + pos + 12ULL, n_rows);
      pos = pos + 16ULL;
      for (u32 i = 0u; i < ws->n_sym_apps; i = i + 1u) {
        SymAppEnt const &a = ws->sym_apps[i];
        if (a.sym_id != s || a.n_args != ar_n) { continue; }
        for (u32 m = 0u; m < ar_n; m = m + 1u) {
          if (!ws_eval_arg_bigrat(ws, ar->pool[a.arg_off + m], &ws->u32_scr[0]) ||
              pos >= cap) { return 0ULL; }
          u64 na = sundance_lira_write_rat_entry(ws->ctx_h, s | (ws->u32_scr[0] << 28u),
                                                 &ws->br_scr0, dst + pos, cap - pos);
          if (na == 0ULL) { return 0ULL; }
          pos = pos + na;
        }
        u32 lv = ws->tid_to_lvar[a.tid];
        if (lv == WS_NONE_U32 || !ws_get_model_rat(ws, lv, &ws->r_scr[0]) ||
            !ws_rat_to_bigrat(ws, &ws->r_scr[0], &ws->br_scr0) || pos >= cap) { return 0ULL; }
        u64 nr = sundance_lira_write_rat_entry(ws->ctx_h, s | (rsk << 28u),
                                               &ws->br_scr0, dst + pos, cap - pos);
        if (nr == 0ULL) { return 0ULL; }
        pos = pos + nr;
      }
    }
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
  if (verdict == LIRA_SAT && ws->use_ufmd != 0u) {
    return ws_emit_ufmd_sat_scpr(ws, out_buf, out_cap);
  }
  TermArena *ar = ws->arena; u32 false_tid = ar->tid_false;
  if (verdict == LIRA_SAT) {
    ar->n_asserts = ws->orig_na;
    if (ws->n_sym_apps > 0u && !ws_materialize_uf_sat_prob(ws)) { return LIRA_UNKNOWN; }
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
    write_u32_le(pay + 0ULL,  0x50435043u); write_u32_le(pay + 4ULL,  1u);
    write_u32_le(pay + 28ULL, ns_f);        write_u32_le(pay + 32ULL, nw_f);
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
  u64 clen = sundance_lira_close_cpcp_lrat(ws->heap, &ws->close_req, pay, pay_cap);
  if (clen == 0ULL) { return LIRA_UNKNOWN; }
  ws_write_scpr(out_buf, 20u | (1u << 16u), static_cast<u32>(plen),
                static_cast<u32>(pay_off), static_cast<u32>(clen), ws->n_cpcp_steps + 1u);
  return LIRA_UNSAT;
}

static bool ws_has_tactic_tri_tail(TermArena const *ar) {
  if (ar->n_asserts == 0u) { return false; }
  u32 r = ar->asserts[ar->n_asserts - 1u];
  if (r >= ar->n_nodes || node_arity(ar->nodes[r]) != ArityCode::INLINE2 ||
      node_op(ar->nodes[r]) != NodeOp::OR) { return false; }
  u32 eq_t = ar->nodes[r].a0; u32 or2 = ar->nodes[r].a1;
  if (eq_t >= ar->n_nodes || or2 >= ar->n_nodes ||
      node_arity(ar->nodes[eq_t]) != ArityCode::INLINE2 ||
      node_op(ar->nodes[eq_t]) != NodeOp::EQ ||
      node_arity(ar->nodes[or2]) != ArityCode::INLINE2 ||
      node_op(ar->nodes[or2]) != NodeOp::OR) { return false; }
  u32 lt1 = ar->nodes[or2].a0; u32 lt2 = ar->nodes[or2].a1;
  if (lt1 >= ar->n_nodes || lt2 >= ar->n_nodes ||
      node_arity(ar->nodes[lt1]) != ArityCode::INLINE2 ||
      node_op(ar->nodes[lt1]) != NodeOp::INT_LT ||
      node_arity(ar->nodes[lt2]) != ArityCode::INLINE2 ||
      node_op(ar->nodes[lt2]) != NodeOp::INT_LT) { return false; }
  u32 a = ar->nodes[eq_t].a0; u32 b = ar->nodes[eq_t].a1;
  return (ar->nodes[lt1].a0 == a && ar->nodes[lt1].a1 == b &&
          ar->nodes[lt2].a0 == b && ar->nodes[lt2].a1 == a) ||
         (ar->nodes[lt1].a0 == b && ar->nodes[lt1].a1 == a &&
          ar->nodes[lt2].a0 == a && ar->nodes[lt2].a1 == b);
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
  u64 arena_cap = (cfg->heap_cap / 2ULL) & ~4095ULL; u64 lira_cap = cfg->heap_cap - arena_cap;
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
  ws->cpcp_mode = solve_only ? 2u : 1u;
  ws->disallow_add_assert = ws_has_tactic_tri_tail(ar) ? 1u : 0u;
  ws->cfg.heap_cap = cfg->heap_cap; ws->cfg.out_cap = cfg->out_cap;
  ws->cfg.max_loops = cfg->max_loops; ws->cfg.max_bb_depth = cfg->max_bb_depth;
  ws->cfg.max_bb_nodes = cfg->max_bb_nodes; ws->cfg.max_pivots = cfg->max_pivots;
  if (!ws_can_support_arena(ws)) { return LIRA_UNKNOWN; }
  u64 ctx_h = sundance_lira_ctx_new(reinterpret_cast<u8 *>(heap_ptr + arena_cap), lira_cap,
                                    cfg->max_bb_depth, cfg->max_bb_nodes, cfg->max_pivots);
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
  if (solve_only) { return v; }
  return ws_cpcp_finalize(ws, v, out_buf, cfg->out_cap);
}

extern \"C\" u64 sundance_lira_solve_cpcp(u64 in_ptr, u64 in_len_and_query, u64 out_ptr,
                                          u64 out_cap, u64 heap_ptr, u64 heap_cap) {
  if (heap_ptr == 0ULL || heap_cap < 262144ULL) { return LIRA_UNKNOWN; }
  LiraSmt2Cfg *cfg = reinterpret_cast<LiraSmt2Cfg *>(heap_ptr + heap_cap - 32ULL);
  cfg->heap_cap = heap_cap - 32ULL; cfg->out_cap = (out_ptr == 0ULL) ? 0ULL : out_cap;
  cfg->max_loops = 524288u; cfg->max_bb_depth = 64u;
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
  cfg->max_loops = (fuel32 != 0u && fuel32 < 524288u) ? fuel32 : 524288u;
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

/-- Functions elaborated in `Sundance.Src.LiraSmt2`. -/
def liraSmt2Fns : List Fn :=
  lira_smt2_rat_fns ++ lira_smt2_lin_fns ++ lira_smt2_atoms_fns ++
  lira_smt2_ops_fns ++ lira_smt2_ops_lin_fns ++
  lira_smt2_usort_fns ++ lira_smt2_bool_fns ++ lira_smt2_uf_fns ++
  lira_smt2_nl_fns ++ lira_smt2_cpcp_fns ++ lira_smt2_cpcp_conf_fns ++
  lira_smt2_cdcl_fns ++ lira_smt2_driver_fns ++ lira_smt2_uf_sat_fns ++
  lira_smt2_ufmd_out_fns ++ lira_smt2_cpcp_out_fns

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
  simp only [liraSmt2Fns, List.append_assoc, List.mem_append] at hf
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact lira_smt2_rat_fns_wf f h
  · exact lira_smt2_lin_fns_wf f h
  · exact lira_smt2_atoms_fns_wf f h
  · exact lira_smt2_ops_fns_wf f h
  · exact lira_smt2_ops_lin_fns_wf f h
  · exact lira_smt2_usort_fns_wf f h
  · exact lira_smt2_bool_fns_wf f h
  · exact lira_smt2_uf_fns_wf f h
  · exact lira_smt2_nl_fns_wf f h
  · exact lira_smt2_cpcp_fns_wf f h
  · exact lira_smt2_cpcp_conf_fns_wf f h
  · exact lira_smt2_cdcl_fns_wf f h
  · exact lira_smt2_driver_fns_wf f h
  · exact lira_smt2_uf_sat_fns_wf f h
  · exact lira_smt2_ufmd_out_fns_wf f h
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
