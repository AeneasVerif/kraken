/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Src.CdclTBase
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.CdclTBase

/-!
# `Sundance.Src.CdclT`: CDCL(T) Theory-Propagator Coordinator & `CC01`/`eLRAT+` Emitter (`P1-3`)

Data-pure `C0++` CDCL(T) theory-propagator coordinator uniting `Egraph`, `ProofForest`, `Ematch`,
and `DtQuant` with `eLRAT+`/`CPCP` (`0x50435043`) + compact `CC01` (`0x31304343`) witness emission:
- Narrow IPASIR-UP callback surface (`notify_assignment`, `notify_new_decision_level`,
  `notify_backtrack`, `cb_decide` for recursive DT base-case testers, `cb_check_found_model`,
  `cb_has_external_clause`, `cb_add_external_clause_lit`).
- Iterative 1-UIP + binary VSIDS max-heap dynamic-variable CDCL(T) solver loop
  (`sundance_cdclt_solve`) supporting runtime theory conflict clauses, lazy N-ary `OP_DISTINCT`,
  certified non-Bool `OP_ITE` lifting, lazy DT lemmas, and deferred quantifier instantiations.
- Assembles closed `cdclTFullModule` (`0` externs, `0` exits, `checkAcyclic == true`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_decl! (wf := true, prune_inline := true) cdclt_solver_a "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline u32 sat_abs(i32 lit) {
  return (lit > 0) ? static_cast<u32>(lit) : static_cast<u32>(-lit);
}
static inline u32 sat_lit_wl(i32 lit) {
  return (sat_abs(lit) << 1u) | ((lit < 0) ? 1u : 0u);
}
static inline void sat_watch_link(CdclTState * st, u32 cid, u32 slot, i32 lit) {
  u32 wl = sat_lit_wl(lit); u32 entry = (cid << 1u) | slot;
  st->w_next[entry] = st->w_head[wl]; st->w_head[wl] = entry;
}
static inline i32 sat_lit_val(const CdclTState * st, i32 lit) {
  i32 a = st->assignments[sat_abs(lit)]; if (a == 0) { return 0; }
  return ((a > 0) == (lit > 0)) ? 1 : -1;
}
static inline void sat_assign_lit(CdclTState * st, i32 lit, u32 reason_cid) {
  u32 v = sat_abs(lit);
  i32 lvl_code = static_cast<i32>(st->decision_level + 1u);
  st->assignments[v] = (lit > 0) ? lvl_code : -lvl_code;
  st->var_level[v] = st->decision_level; st->var_reason[v] = reason_cid;
  st->sat_trail[st->trail_len] = lit; st->trail_len += 1u; st->stat_propagations += 1ULL;
}

static bool sat_ensure_cdb(CdclTState * st, u32 add_lits) {
  if (st->n_clauses >= st->cap_clauses) {
    u32 ncap = (st->cap_clauses < 64u) ? 64u : (st->cap_clauses * 2u);
    u32 * no = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nl = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nw = reinterpret_cast<u32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 8ULL, 4ULL));
    if (no == nullptr || nl == nullptr || nw == nullptr) { return false; }
    for (u32 i = 0u; i < st->n_clauses; i = i + 1u) {
      no[i] = st->cdb_offs[i]; nl[i] = st->cdb_lens[i];
    }
    for (u32 i = 0u; i < st->n_clauses * 2u; i = i + 1u) { nw[i] = st->w_next[i]; }
    st->cdb_offs = no; st->cdb_lens = nl; st->w_next = nw; st->cap_clauses = ncap;
  }
  if (add_lits > st->cap_cdb_lits - st->n_cdb_lits) {
    u32 want = st->n_cdb_lits + add_lits;
    u32 ncap = (st->cap_cdb_lits < 256u) ? 256u : st->cap_cdb_lits;
    while (ncap < want && ncap < 0x40000000u) { ncap = ncap << 1u; }
    if (ncap < want) { return false; }
    i32 * nb = reinterpret_cast<i32 *>(st->arena.alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (nb == nullptr) { return false; }
    for (u32 i = 0u; i < st->n_cdb_lits; i = i + 1u) { nb[i] = st->cdb_lits[i]; }
    st->cdb_lits = nb; st->cap_cdb_lits = ncap;
  }
  return true;
}

static inline void sat_full_backtrack(CdclTState * st, u32 target_lvl) {
  if (target_lvl >= st->decision_level) { return; }
  u32 lim = st->sat_level_lim[target_lvl];
  while (st->trail_len > lim) {
    st->trail_len = st->trail_len - 1u; i32 lit = st->sat_trail[st->trail_len];
    u32 v = sat_abs(lit);
    st->saved_phase[v] = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    st->assignments[v] = 0; st->var_level[v] = 0u; st->var_reason[v] = CPC_NONE_ID;
    cdclt_heap_insert(st, v);
  }
  if (st->qhead > lim) { st->qhead = lim; }
  if (st->trail_notified > lim) { st->trail_notified = lim; }
  cdclt_backtrack_theories(st, target_lvl);
  while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
    i32 nlit = st->sat_trail[st->trail_notified]; st->trail_notified += 1u;
    cdclt_notify_assignment(st, nlit);
  }
}

static u32 sat_store_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  if (n_lits == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
  if (!sat_ensure_cdb(st, n_lits)) { st->theory_incomplete = 1u; return CPC_NONE_ID; }
  u32 cid = st->n_clauses; u32 off = st->n_cdb_lits; u32 w = 0u;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 l = lits[i]; if (l == 0) { continue; }
    bool dup = false;
    for (u32 j = 0u; j < w; j = j + 1u) {
      if (st->cdb_lits[off + j] == -l) { return CPC_NONE_ID; }
      if (st->cdb_lits[off + j] == l) { dup = true; break; }
    }
    if (!dup) { st->cdb_lits[off + w] = l; w = w + 1u; }
  }
  if (w == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
  st->n_cdb_lits = off + w; st->cdb_offs[cid] = off; st->cdb_lens[cid] = w;
  st->n_clauses = cid + 1u; return cid;
}

static inline u32 sat_watch_rank(const CdclTState * st, i32 l) {
  i32 val = sat_lit_val(st, l); u32 lv = st->var_level[sat_abs(l)];
  if (val > 0) { return 0xC0000000u - ((lv < 0x3FFFFFFFu) ? lv : 0x3FFFFFFFu); }
  if (val == 0) { return 0x80000000u; }
  return (lv < 0x7FFFFFFFu) ? lv : 0x7FFFFFFFu;
}

static inline void sat_order_top2(CdclTState * st, u32 off, u32 clen) {
  for (u32 pos = 0u; pos < 2u; pos = pos + 1u) {
    u32 best = pos; u32 br = sat_watch_rank(st, st->cdb_lits[off + pos]);
    for (u32 j = pos + 1u; j < clen; j = j + 1u) {
      u32 rj = sat_watch_rank(st, st->cdb_lits[off + j]);
      if (rj > br) { best = j; br = rj; }
    }
    if (best != pos) {
      i32 tmp = st->cdb_lits[off + pos];
      st->cdb_lits[off + pos] = st->cdb_lits[off + best]; st->cdb_lits[off + best] = tmp;
    }
  }
}

u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits) {
  u32 cid = sat_store_cdb_clause(st, lits, n_lits);
  if (cid == CPC_NONE_ID) { return CPC_NONE_ID; }
  u32 off = st->cdb_offs[cid]; u32 clen = st->cdb_lens[cid];
  if (clen == 1u) {
    i32 l0 = st->cdb_lits[off]; i32 v0 = sat_lit_val(st, l0); u32 lv0 = st->var_level[sat_abs(l0)];
    if (v0 < 0 && lv0 == 0u) { st->root_unsat = 1u; return cid; }
    if (v0 > 0 && lv0 == 0u) { return cid; }
    if (st->decision_level > 0u) { sat_full_backtrack(st, 0u); }
    sat_assign_lit(st, l0, cid); return cid;
  }
  sat_order_top2(st, off, clen);
  i32 l0 = st->cdb_lits[off]; i32 l1 = st->cdb_lits[off + 1u];
  sat_watch_link(st, cid, 0u, l0); sat_watch_link(st, cid, 1u, l1);
  i32 v0 = sat_lit_val(st, l0); i32 v1 = sat_lit_val(st, l1);
  if (v1 >= 0) { return cid; }
  u32 max_fl = st->var_level[sat_abs(l1)];
  if (v0 >= 0) {
    if (v0 == 0) {
      if (st->decision_level > max_fl) { sat_full_backtrack(st, max_fl); }
      sat_assign_lit(st, l0, cid);
    } else if (st->var_level[sat_abs(l0)] > max_fl) {
      sat_full_backtrack(st, max_fl); sat_assign_lit(st, l0, cid);
    }
    return cid;
  }
  u32 top_fl = st->var_level[sat_abs(l0)];
  if (top_fl == 0u) { st->root_unsat = 1u; return cid; }
  if (max_fl < top_fl) {
    sat_full_backtrack(st, max_fl); sat_assign_lit(st, l0, cid);
  } else if (st->decision_level > top_fl) {
    sat_full_backtrack(st, top_fl);
  }
  return cid;
}

static u32 sat_import_ext_clauses(CdclTState * st) {
  u32 first_cid = st->n_clauses;
  while (st->ext_read_pos < st->ext_write_pos) {
    u32 start = st->ext_read_pos; u32 len = 0u;
    while (start + len < st->ext_write_pos && st->ext_lits[start + len] != 0) { len += 1u; }
    st->ext_read_pos = (start + len < st->ext_write_pos) ? (start + len + 1u) : st->ext_write_pos;
    if (len == 0u) {
      st->root_unsat = 1u; st->ext_read_pos = 0u; st->ext_write_pos = 0u; return CPC_NONE_ID;
    }
    sat_store_cdb_clause(st, st->ext_lits + start, len);
    if (st->root_unsat != 0u) {
      st->ext_read_pos = 0u; st->ext_write_pos = 0u; return CPC_NONE_ID;
    }
  }
  st->ext_read_pos = 0u; st->ext_write_pos = 0u;
  u32 end_cid = st->n_clauses;
  if (first_cid >= end_cid) { return CPC_NONE_ID; }
  u32 min_bt = st->decision_level;
  for (u32 cid = first_cid; cid < end_cid; cid = cid + 1u) {
    u32 off = st->cdb_offs[cid]; u32 clen = st->cdb_lens[cid];
    if (clen == 1u) {
      i32 l0 = st->cdb_lits[off]; i32 v0 = sat_lit_val(st, l0);
      u32 lv0 = st->var_level[sat_abs(l0)];
      if (v0 < 0 && lv0 == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
      if (!(v0 > 0 && lv0 == 0u)) { min_bt = 0u; }
    } else {
      sat_order_top2(st, off, clen);
      i32 l0 = st->cdb_lits[off]; i32 l1 = st->cdb_lits[off + 1u];
      i32 v0 = sat_lit_val(st, l0); i32 v1 = sat_lit_val(st, l1);
      if (v1 < 0) {
        u32 max_fl = st->var_level[sat_abs(l1)];
        if (v0 == 0 || (v0 > 0 && st->var_level[sat_abs(l0)] > max_fl)) {
          if (max_fl < min_bt) { min_bt = max_fl; }
        } else if (v0 < 0) {
          u32 top_fl = st->var_level[sat_abs(l0)];
          if (top_fl == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
          u32 req = (max_fl < top_fl) ? max_fl : top_fl;
          if (req < min_bt) { min_bt = req; }
        }
      }
    }
  }
  if (min_bt < st->decision_level) { sat_full_backtrack(st, min_bt); }
  u32 conflict_cid = CPC_NONE_ID; u32 conflict_lvl = st->decision_level + 1u;
  for (u32 cid = first_cid; cid < end_cid; cid = cid + 1u) {
    u32 off = st->cdb_offs[cid]; u32 clen = st->cdb_lens[cid];
    if (clen == 1u) {
      i32 l0 = st->cdb_lits[off]; i32 v0 = sat_lit_val(st, l0);
      if (v0 < 0) {
        if (st->decision_level == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
        conflict_cid = cid; conflict_lvl = st->decision_level;
      } else if (v0 == 0) {
        sat_assign_lit(st, l0, cid);
      }
    } else {
      sat_order_top2(st, off, clen);
      i32 l0 = st->cdb_lits[off]; i32 l1 = st->cdb_lits[off + 1u];
      sat_watch_link(st, cid, 0u, l0); sat_watch_link(st, cid, 1u, l1);
      i32 v0 = sat_lit_val(st, l0); i32 v1 = sat_lit_val(st, l1);
      if (v1 < 0) {
        if (v0 == 0) {
          sat_assign_lit(st, l0, cid);
        } else if (v0 < 0) {
          u32 top_fl = st->var_level[sat_abs(l0)];
          if (top_fl == 0u) { st->root_unsat = 1u; return CPC_NONE_ID; }
          if (conflict_cid == CPC_NONE_ID || top_fl < conflict_lvl) {
            conflict_cid = cid; conflict_lvl = top_fl;
          }
        }
      }
    }
  }
  if (conflict_cid != CPC_NONE_ID && st->decision_level > conflict_lvl) {
    sat_full_backtrack(st, conflict_lvl);
  }
  return conflict_cid;
}

static inline void sat_rescale_act(CdclTState * st) {
  for (u32 i = 1u; i <= st->n_vars; i = i + 1u) { st->var_act[i] = st->var_act[i] >> 1u; }
  st->act_inc = st->act_inc >> 1u; if (st->act_inc == 0u) { st->act_inc = 1u; }
  u32 idx = st->heap_sz >> 1u;
  while (idx > 0u) { cdclt_heap_down(st, idx); idx = idx - 1u; }
}
static inline void sat_bump_var_act(CdclTState * st, u32 v) {
  if (v == 0u || v > st->n_vars) { return; }
  st->var_act[v] = st->var_act[v] + st->act_inc;
  if (st->var_act[v] > 0x40000000u) { sat_rescale_act(st); }
  else if (st->dec_pos[v] != 0u) { cdclt_heap_up(st, st->dec_pos[v]); }
}

static bool sat_analyze_conflict(CdclTState * st, u32 conflict_cid) {
  if (st->decision_level == 0u) { return false; }
  st->seen_gen = st->seen_gen + 1u;
  if (st->seen_gen == 0u) {
    for (u32 v = 1u; v <= st->n_vars; v = v + 1u) { st->seen_stamp[v] = 0u; }
    st->seen_gen = 1u;
  }
  u32 sgen = st->seen_gen;
  u32 learnt_len = 1u; u32 path_c = 0u; u32 cur_cid = conflict_cid;
  u32 t_idx = st->trail_len; i32 p_lit = 0; u32 guard = 0u;
  while (guard <= st->n_vars + 2u) {
    guard = guard + 1u;
    if (cur_cid != CPC_NONE_ID) {
      u32 off = st->cdb_offs[cur_cid]; u32 len = st->cdb_lens[cur_cid];
      for (u32 j = 0u; j < len; j = j + 1u) {
        i32 qlit = st->cdb_lits[off + j]; u32 qv = sat_abs(qlit);
        if (qlit == p_lit || st->seen_stamp[qv] == sgen || st->var_level[qv] == 0u) { continue; }
        st->seen_stamp[qv] = sgen; sat_bump_var_act(st, qv);
        if (st->var_level[qv] >= st->decision_level) { path_c = path_c + 1u; }
        else if (learnt_len <= st->cap_vars) {
          st->learnt_buf[learnt_len] = qlit; learnt_len = learnt_len + 1u;
        }
      }
    }
    while (t_idx > 0u) {
      t_idx = t_idx - 1u; i32 tl = st->sat_trail[t_idx]; u32 tv = sat_abs(tl);
      if (st->seen_stamp[tv] == sgen && st->var_level[tv] == st->decision_level) {
        p_lit = tl; cur_cid = st->var_reason[tv]; st->seen_stamp[tv] = 0u; path_c -= 1u; break;
      }
    }
    if (path_c == 0u) { break; }
  }
  if (p_lit == 0) { return false; }
  st->act_inc = st->act_inc + (st->act_inc >> 4u) + 1u;
  if (st->act_inc > 0x40000000u) { sat_rescale_act(st); }
  st->confl_since_rst = st->confl_since_rst + 1u;
  st->learnt_buf[0u] = -p_lit; u32 bt_lvl = 0u; u32 bt_idx = 1u;
  for (u32 i = 1u; i < learnt_len; i = i + 1u) {
    u32 lv = st->var_level[sat_abs(st->learnt_buf[i])];
    if (lv > bt_lvl) { bt_lvl = lv; bt_idx = i; }
  }
  if (learnt_len >= 2u && bt_idx > 1u) {
    i32 tmp = st->learnt_buf[1u];
    st->learnt_buf[1u] = st->learnt_buf[bt_idx]; st->learnt_buf[bt_idx] = tmp;
  }
  u32 lcid = sat_store_cdb_clause(st, st->learnt_buf, learnt_len);
  if (lcid == CPC_NONE_ID) { st->theory_incomplete = 1u; return true; }
  if (st->cdb_lens[lcid] >= 2u) {
    u32 loff = st->cdb_offs[lcid];
    sat_watch_link(st, lcid, 0u, st->cdb_lits[loff]);
    sat_watch_link(st, lcid, 1u, st->cdb_lits[loff + 1u]);
  }
  sat_full_backtrack(st, bt_lvl); sat_assign_lit(st, -p_lit, lcid);
  return true;
}

static u32 sat_propagate_2wl(CdclTState * st) {
  while (st->qhead < st->trail_len) {
    i32 p = st->sat_trail[st->qhead]; st->qhead = st->qhead + 1u;
    u32 false_wl = sat_lit_wl(-p); u32 cur = st->w_head[false_wl]; u32 prev = CPC_NONE_ID;
    while (cur != CPC_NONE_ID) {
      u32 nxt = st->w_next[cur]; u32 cid = cur >> 1u; u32 slot = cur & 1u;
      u32 off = st->cdb_offs[cid]; u32 len = st->cdb_lens[cid];
      i32 other = st->cdb_lits[off + (slot ^ 1u)]; i32 oval = sat_lit_val(st, other);
      if (oval > 0) { prev = cur; cur = nxt; continue; }
      u32 rep = 0u;
      for (u32 k = 2u; k < len; k = k + 1u) {
        if (sat_lit_val(st, st->cdb_lits[off + k]) >= 0) { rep = k; break; }
      }
      if (rep != 0u) {
        if (prev == CPC_NONE_ID) { st->w_head[false_wl] = nxt; } else { st->w_next[prev] = nxt; }
        i32 nl = st->cdb_lits[off + rep];
        st->cdb_lits[off + rep] = st->cdb_lits[off + slot]; st->cdb_lits[off + slot] = nl;
        sat_watch_link(st, cid, slot, nl); cur = nxt; continue;
      }
      prev = cur;
      if (oval < 0) { return cid; }
      sat_assign_lit(st, other, cid); cur = nxt;
    }
  }
  return CPC_NONE_ID;
}

static inline u32 sat_luby(u32 x) {
  u32 size = 1u; u32 seq = 0u;
  while (size < x + 1u && size < 0x40000000u) { size = (size << 1u) + 1u; seq = seq + 1u; }
  while (size - 1u != x) {
    size = (size - 1u) >> 1u; seq = seq - 1u;
    if (x >= size) { x = x - size; }
  }
  return 1u << ((seq < 20u) ? seq : 20u);
}

u64 cdclt_solve_loop(CdclTState * st, u32 max_iters) {
  if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
  u64 lim_iters = (max_iters == 0u) ? 200000000ULL : static_cast<u64>(max_iters);
  u64 max_confl = (max_iters == 0u) ? 2000000ULL : static_cast<u64>(max_iters);
  u64 start_confl = st->stat_conflicts;
  for (u64 iter = 0ULL; iter < lim_iters && (st->stat_conflicts - start_confl) < max_confl;
       iter = iter + 1ULL) {
    if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
    if (st->ext_read_pos < st->ext_write_pos) {
      u32 ext_conf = sat_import_ext_clauses(st);
      if (st->root_unsat != 0u) { return SOLVE_UNSAT; }
      if (ext_conf != CPC_NONE_ID) {
        u32 prev_cl = st->n_clauses;
        if (!sat_analyze_conflict(st, ext_conf)) { return SOLVE_UNSAT; }
        if (st->n_clauses == prev_cl && st->theory_incomplete != 0u) { return SOLVE_UNKNOWN; }
        continue;
      }
    }
    u32 prop_conf = sat_propagate_2wl(st);
    if (prop_conf != CPC_NONE_ID) {
      st->stat_conflicts += 1ULL;
      u32 prev_cl = st->n_clauses;
      if (!sat_analyze_conflict(st, prop_conf)) { return SOLVE_UNSAT; }
      if (st->n_clauses == prev_cl && st->theory_incomplete != 0u) { return SOLVE_UNKNOWN; }
      continue;
    }
    while (st->trail_notified < st->trail_len && st->ext_read_pos == st->ext_write_pos) {
      i32 nlit = st->sat_trail[st->trail_notified]; st->trail_notified += 1u;
      cdclt_notify_assignment(st, nlit);
    }
    if (st->ext_read_pos < st->ext_write_pos) { continue; }
    if (st->n_dist_cliques > 0u && cdclt_check_dist_cliques(st, false)) { continue; }
    if (st->ext_read_pos < st->ext_write_pos) { continue; }
    if (st->confl_since_rst >= st->restart_lim && st->decision_level > 0u) {
      sat_full_backtrack(st, 0u); st->confl_since_rst = 0u;
      st->rst_cnt = st->rst_cnt + 1u;
      st->restart_lim = sat_luby(st->rst_cnt) * 64u;
      continue;
    }
    i32 dec_lit = cdclt_cb_decide(st);
    if (dec_lit == 0) {
      u32 best_v = cdclt_heap_pop_unassigned(st);
      if (best_v != 0u) {
        i32 bv = static_cast<i32>(best_v);
        dec_lit = (st->saved_phase[best_v] < static_cast<i8>(0)) ? -bv : bv;
      }
    }
    if (dec_lit != 0) {
      st->sat_level_lim[st->decision_level] = st->trail_len;
      if (!cdclt_notify_new_level(st)) { return SOLVE_UNKNOWN; }
      sat_assign_lit(st, dec_lit, CPC_NONE_ID); continue;
    }
    if (cdclt_cb_check_found_model(st)) {
      if (st->ext_read_pos < st->ext_write_pos || st->heap_sz > 0u) { continue; }
      return (st->theory_incomplete != 0u) ? SOLVE_UNKNOWN : SOLVE_SAT;
    }
  }
  return SOLVE_UNKNOWN;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_solver_b "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {
u32 sat_append_cdb_clause(CdclTState * st, const i32 * lits, u32 n_lits);
u64 cdclt_solve_loop(CdclTState * st, u32 max_iters);

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses) {
  u64 base = reinterpret_cast<u64>(arena_ptr);
  u64 pad = (base == 0ULL) ? 16ULL : ((8ULL - (base & 7ULL)) & 7ULL);
  u64 st_sz = sizeof(CdclTState);
  if (arena_cap < pad + st_sz + 1024ULL) { return 0ULL; }
  u8 * st_bytes = reinterpret_cast<u8 *>(base + pad);
  for (u64 i = 0ULL; i < st_sz; i = i + 1ULL) { st_bytes[i] = 0u; }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_bytes);
  if (!cdclt_init_state(st, reinterpret_cast<u8 *>(base + pad + st_sz),
                        arena_cap - pad - st_sz, cap_terms, cap_vars, cap_clauses)) {
    return 0ULL;
  }
  return reinterpret_cast<u64>(st);
}
extern \"C\" u32 sundance_cdclt_add_sort(u64 st_h, u32 kind, u32 a, u32 b) {
  return dag_add_sort(reinterpret_cast<CdclTState *>(st_h)->dag, kind, a, b);
}
extern \"C\" u32 sundance_cdclt_add_sym(u64 st_h, u32 kind, u32 arity,
                                        u32 ret_sort, const u32 * arg_sorts) {
  return dag_add_sym(reinterpret_cast<CdclTState *>(st_h)->dag, kind, arity, ret_sort, arg_sorts);
}
extern \"C\" u32 sundance_cdclt_mk_app(u64 st_h, u32 sym_id, const u32 * arg_tids,
                                       u32 arity, u32 sort_id) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 tid = dag_mk_sym_app(st->dag, sym_id, arg_tids, arity, sort_id);
  if (tid != CPC_NONE_ID) {
    eg_import_dag_term(st->eg, st->dag, tid); pf_sync_from_egraph(st->pf, st->eg);
  }
  return tid;
}
extern \"C\" u32 sundance_cdclt_mk_eq_term(u64 st_h, u32 lhs_tid, u32 rhs_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 a = (lhs_tid <= rhs_tid) ? lhs_tid : rhs_tid;
  u32 b = (lhs_tid <= rhs_tid) ? rhs_tid : lhs_tid;
  return dag_mk_node(st->dag, OP_EQ, AR_INLINE2, a, b, st->dag->bool_sort);
}
extern \"C\" u32 sundance_cdclt_mk_not_term(u64 st_h, u32 inner_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_NOT, AR_INLINE1, inner_tid, 0u, st->dag->bool_sort);
}
extern \"C\" u32 sundance_cdclt_mk_or2_term(u64 st_h, u32 a_tid, u32 b_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_OR, AR_INLINE2, a_tid, b_tid, st->dag->bool_sort);
}
extern \"C\" i32 sundance_cdclt_intern_lit(u64 st_h, u32 formula_tid) {
  return cdclt_intern_formula_lit(reinterpret_cast<CdclTState *>(st_h), formula_tid);
}
extern \"C\" i32 sundance_cdclt_tseitin_lit(u64 st_h, u32 formula_tid) {
  return cdclt_tseitin_encode(reinterpret_cast<CdclTState *>(st_h), formula_tid);
}
extern \"C\" u32 sundance_cdclt_mk_and2_term(u64 st_h, u32 a_tid, u32 b_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dag_mk_node(st->dag, OP_AND, AR_INLINE2, a_tid, b_tid, st->dag->bool_sort);
}
extern \"C\" i32 sundance_cdclt_new_bool_var(u64 st_h) {
  return cdclt_new_var(reinterpret_cast<CdclTState *>(st_h), ATOM_BOOL, CPC_NONE_ID, 0u,
                       CPC_NONE_ID);
}
extern \"C\" u32 sundance_cdclt_add_clause(u64 st_h, const i32 * lits, u32 n_lits) {
  return sat_append_cdb_clause(reinterpret_cast<CdclTState *>(st_h), lits, n_lits);
}
extern \"C\" u32 sundance_cdclt_register_dt_sort(u64 st_h, u32 sort_id, u32 is_rec) {
  return dt_register_sort(reinterpret_cast<CdclTState *>(st_h)->dq, sort_id, is_rec != 0u);
}
extern \"C\" u32 sundance_cdclt_register_dt_ctor(u64 st_h, u32 dt_idx_and_ar, u32 ctor_sym,
                                                 const u32 * sel_syms, const u32 * sel_sorts) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return dt_register_ctor(st->dq, st->dag, dt_idx_and_ar & 0xFFFFu, ctor_sym,
                          sel_syms, sel_sorts, dt_idx_and_ar >> 16u);
}
extern \"C\" i32 sundance_cdclt_mk_dt_tester_lit(u64 st_h, u32 ctor_idx, u32 term_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  u32 eid = eg_import_dag_term(st->eg, st->dag, term_tid);
  pf_sync_from_egraph(st->pf, st->eg);
  return (eid == CPC_NONE_ID) ? 0 : cdclt_mk_dt_tester_lit_eid(st, ctor_idx, eid);
}
extern \"C\" u32 sundance_cdclt_register_quant(u64 st_h, i32 quant_lit, u32 flags_nvars,
                                               const u32 * var_syms, const u32 * var_sorts,
                                               u32 body_tid) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return quant_register_explicit(st->dq, st->dag, st->eg, st->em, quant_lit,
                                 flags_nvars & 0xFFu, var_syms, var_sorts, flags_nvars >> 8u,
                                 body_tid);
}
extern \"C\" void sundance_cdclt_notify_assignment(u64 st_h, i32 lit) {
  cdclt_notify_assignment(reinterpret_cast<CdclTState *>(st_h), lit);
}
extern \"C\" u32 sundance_cdclt_new_level(u64 st_h) {
  return cdclt_notify_new_level(reinterpret_cast<CdclTState *>(st_h)) ? 1u : 0u;
}
extern \"C\" void sundance_cdclt_backtrack(u64 st_h, u32 target_lvl) {
  cdclt_notify_backtrack(reinterpret_cast<CdclTState *>(st_h), target_lvl);
}
extern \"C\" i32 sundance_cdclt_cb_decide(u64 st_h) {
  return cdclt_cb_decide(reinterpret_cast<const CdclTState *>(st_h));
}
extern \"C\" u32 sundance_cdclt_cb_check_model(u64 st_h) {
  return cdclt_cb_check_found_model(reinterpret_cast<CdclTState *>(st_h)) ? 1u : 0u;
}
extern \"C\" u32 sundance_cdclt_has_ext_clause(u64 st_h) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  return (st->ext_read_pos < st->ext_write_pos) ? 1u : 0u;
}
extern \"C\" i32 sundance_cdclt_pop_ext_lit(u64 st_h) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (st->ext_read_pos >= st->ext_write_pos) { return 0; }
  i32 l = st->ext_lits[st->ext_read_pos]; st->ext_read_pos += 1u;
  if (st->ext_read_pos >= st->ext_write_pos) { st->ext_read_pos = 0u; st->ext_write_pos = 0u; }
  return l;
}
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters) {
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (st == nullptr) { return SOLVE_UNKNOWN; }
  u64 v = cdclt_solve_loop(st, max_iters);
  if (st->cpcp_mode != 0u && v == SOLVE_UNSAT && st->saw_top_false == 0u &&
      st->cpcp_unprovable != 0u) {
    return SOLVE_UNKNOWN;
  }
  return v;
}
extern \"C\" u32 sundance_cdclt_num_steps(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_steps;
}
extern \"C\" u32 sundance_cdclt_num_cc01(u64 st_h) {
  return reinterpret_cast<const CdclTState *>(st_h)->n_cc01_blobs;
}
extern \"C\" u64 sundance_cdclt_cc01_ptr(u64 st_h, u32 idx) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  if (idx >= st->n_cc01_blobs) { return 0ULL; }
  return reinterpret_cast<u64>(st->aux_bytes + st->cc01_offs[idx]);
}
extern \"C\" u32 sundance_cdclt_cc01_len(u64 st_h, u32 idx) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  return (idx >= st->n_cc01_blobs) ? 0u : st->cc01_lens[idx];
}
extern \"C\" u32 sundance_cdclt_write_cpcp_cert(u64 st_h, u8 * out_buf, u32 out_cap) {
  const CdclTState * st = reinterpret_cast<const CdclTState *>(st_h);
  u32 step_bytes = st->n_step_words * 4u;
  u32 step_aligned = (step_bytes + 7u) & (~7u);
  u32 aux_aligned = (st->n_aux_bytes + 7u) & (~7u);
  u32 total = 64u + step_aligned + aux_aligned;
  if (out_buf == nullptr || total > out_cap) { return 0u; }
  for (u32 i = 0u; i < total; i = i + 1u) { out_buf[i] = static_cast<u8>(0u); }
  u32 * hdr = reinterpret_cast<u32 *>(out_buf);
  hdr[0u] = CPC_CERT_MAGIC; hdr[1u] = CPC_WIRE_VERSION;
  hdr[7u] = st->n_steps;    hdr[8u] = st->n_step_words;
  hdr[9u] = st->max_levels; hdr[10u] = 4096u; hdr[11u] = st->n_aux_bytes;
  u32 * dst_steps = reinterpret_cast<u32 *>(out_buf + 64u);
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) { dst_steps[i] = st->step_words[i]; }
  u8 * dst_aux = out_buf + 64u + step_aligned;
  for (u32 i = 0u; i < st->n_aux_bytes; i = i + 1u) { dst_aux[i] = st->aux_bytes[i]; }
  return total;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_prob_load "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

static inline u32 cd_rd32(const u8 * p, u64 off) {
  return static_cast<u32>(p[off]) | (static_cast<u32>(p[off + 1ULL]) << 8u) |
         (static_cast<u32>(p[off + 2ULL]) << 16u) | (static_cast<u32>(p[off + 3ULL]) << 24u);
}
static inline u64 cd_rd64(const u8 * p, u64 off) {
  return static_cast<u64>(cd_rd32(p, off)) | (static_cast<u64>(cd_rd32(p, off + 4ULL)) << 32ULL);
}
static inline u64 cd_align8(u64 x) { return (x + 7ULL) & (~7ULL); }

static u64 cd_dag_hash(const DagView * d, u32 a0, u32 a1, u32 op_ar, u32 sort_id) {
  u32 ar = op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(sort_id));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(a1));
    for (u32 i = 0u; i < a1; i = i + 1u) { h = fx_mix64(h ^ static_cast<u64>(d->pool[a0 + i])); }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  }
  return h;
}

static bool cd_is_supported_prob(const DagView * d, u32 orig_nn) {
  for (u32 s = 0u; s < d->n_sorts; s = s + 1u) {
    u32 k = d->sorts[s].kind;
    if (k > SORT_USORT && k != SORT_DT) { return false; }
  }
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i];
    u32 op = node_op(nd); u32 ar = node_ar(nd);
    bool is_arr_op = (op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
                      op == OP_ARRAY_CONST || op == OP_ARRAY_DEQ_DIFF);
    bool is_int_term_op = (op >= 0x0020u && op <= 0x0024u);
    if (op >= 0x0020u && op < 0x00A0u && !is_arr_op && !is_int_term_op) { return false; }
    if (op == OP_ITE && (ar != AR_POOLED || nd.a1 != 3u)) { return false; }
    if (op == OP_DISTINCT) {
      if (ar == AR_POOLED && nd.a1 >= 2u && nd.a1 <= 512u && nd.a0 < d->n_pool &&
          d->pool[nd.a0] < orig_nn) {
        u32 csid = d->nodes[d->pool[nd.a0]].sort_id;
        u32 ck = (csid < d->n_sorts) ? d->sorts[csid].kind : SORT_BOOL;
        if (ck == SORT_BOOL || ck == SORT_DT) { return false; }
      } else if (ar != AR_INLINE2) {
        return false;
      }
    }
    if (op == OP_EQ && ar != AR_INLINE2) { return false; }
  }
  return true;
}

static bool cd_import_ground_nodes(CdclTState * st, u32 orig_nn, u8 * has_var) {
  DagView * d = st->dag;
  if (eg_import_dag_term(st->eg, d, d->true_term) == CPC_NONE_ID ||
      eg_import_dag_term(st->eg, d, d->false_term) == CPC_NONE_ID) {
    return false;
  }
  for (u32 i = 0u; i < orig_nn; i = i + 1u) {
    NodeRec const & nd = d->nodes[i]; u32 op = node_op(nd); u32 ar = node_ar(nd);
    u8 hv = 0u;
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      if (nd.a0 < d->n_syms && sym_kind(d->syms[nd.a0]) == SYM_VAR) { hv = 1u; }
    } else if (op == OP_FORALL || op == OP_EXISTS) {
      hv = 1u;
    } else if (ar == AR_INLINE1 && nd.a0 < i) {
      hv = has_var[nd.a0];
    } else if (op == OP_DT_TESTER && ar == AR_INLINE2 && nd.a1 < i) {
      hv = has_var[nd.a1];
    } else if (ar == AR_INLINE2 && nd.a0 < i && nd.a1 < i) {
      hv = has_var[nd.a0] | has_var[nd.a1];
    } else if (ar == AR_SYM_APP && nd.a1 > 1u) {
      for (u32 j = 1u; j < nd.a1; j = j + 1u) { hv = hv | has_var[d->pool[nd.a0 + j]]; }
    } else if (ar == AR_POOLED) {
      for (u32 j = 0u; j < nd.a1; j = j + 1u) { hv = hv | has_var[d->pool[nd.a0 + j]]; }
    }
    has_var[i] = hv;
    if (hv != 0u && op >= 0x0020u && op <= 0x0024u) { return false; }
    if (hv == 0u) {
      if (op == OP_INT_NEG && ar == AR_LITERAL) {
        if (eg_register_atom(st->eg, i, true) == CPC_NONE_ID) { return false; }
      } else if ((op == OP_SYM_REF && nd.sort_id != d->bool_sort) || op == OP_SYM_APP ||
                 (op == OP_ITE && nd.sort_id != d->bool_sort) ||
                 op == OP_INT_POS || (op >= 0x0020u && op <= 0x0024u) ||
                 op == OP_ARRAY_SELECT || op == OP_ARRAY_STORE ||
                 op == OP_ARRAY_CONST || op == OP_ARRAY_DEQ_DIFF) {
        if (eg_import_dag_term(st->eg, d, i) == CPC_NONE_ID) { return false; }
      }
    }
  }
  pf_sync_from_egraph(st->pf, st->eg);
  return true;
}

static bool cd_encode_prob_asserts(CdclTState * st) {
  DagView * d = st->dag;
  u32 stk_cap = (st->cap_vars > 1024u) ? st->cap_vars : 1024u;
  u32 * stk = reinterpret_cast<u32 *>(st->arena.alloc_bytes(stk_cap * 8ULL, 4ULL));
  if (stk == nullptr) { return false; }
  u32 orig_na = st->orig_n_prob_asserts;
  for (u32 a = 0u; a < orig_na; a = a + 1u) {
    u32 root = st->prob_asserts[a];
    if (root >= st->orig_n_nodes) { return false; }
    st->u32_scr[0] = a;
    u32 root_step = st->n_steps;
    cdclt_emit_step(st, STEP_ASSUME, root, st->u32_scr, 1u);
    if (node_op(d->nodes[root]) == OP_BOOL_FALSE) {
      if (st->saw_top_false == 0u) {
        st->saw_top_false = 1u;
        st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
      }
      st->root_unsat = 1u;
    }
    stk[0] = root; stk[1] = root_step; u32 sp = 1u;
    while (sp > 0u) {
      sp = sp - 1u; u32 cur = stk[sp * 2u]; u32 cur_step = stk[sp * 2u + 1u];
      NodeRec const & nd = d->nodes[cur];
      if (node_op(nd) == OP_AND && (node_ar(nd) == AR_INLINE2 || node_ar(nd) == AR_POOLED)) {
        u32 nc = (node_ar(nd) == AR_INLINE2) ? 2u : nd.a1;
        if (sp + nc > stk_cap) { return false; }
        for (u32 k = 0u; k < nc; k = k + 1u) {
          u32 ch = (node_ar(nd) == AR_INLINE2) ? ((k == 0u) ? nd.a0 : nd.a1) : d->pool[nd.a0 + k];
          u32 cstep = st->n_steps;
          if (cdclt_ensure_steps(st, 7u)) {
            u32 off = st->n_step_words;
            st->step_words[off] = 0x0040u;        st->step_words[off + 1u] = ch;
            st->step_words[off + 2u] = 1u;        st->step_words[off + 3u] = 2u;
            st->step_words[off + 4u] = cur_step;
            st->step_words[off + 5u] = cur;       st->step_words[off + 6u] = k;
            st->n_step_words = off + 7u;          st->n_steps = cstep + 1u;
          } else {
            st->cpcp_failed = 1u;
          }
          if (node_op(d->nodes[ch]) == OP_BOOL_FALSE) {
            if (st->saw_top_false == 0u) {
              st->saw_top_false = 1u;
              st->top_false_steps = st->n_steps; st->top_false_words = st->n_step_words;
            }
            st->root_unsat = 1u;
          }
          stk[(sp + (nc - 1u - k)) * 2u] = ch;
          stk[(sp + (nc - 1u - k)) * 2u + 1u] = cstep;
        }
        sp = sp + nc;
      } else {
        i32 lit = cdclt_cpcp_tseitin_encode(st, cur);
        if (lit == 0) { return false; }
        if (lit > 0 && static_cast<u32>(lit) <= st->cap_vars && st->var_fact_step != nullptr) {
          st->var_fact_step[static_cast<u32>(lit)] = cur_step;
        }
        st->i32_scr[0] = lit;
        if (cdclt_cpcp_add_base_cl(st, st->i32_scr, 1u) && st->n_base_cl > 0u) {
          st->base_step[st->n_base_cl - 1u] = cur_step;
        }
        cdclt_queue_ext_clause(st, st->i32_scr, 1u);
      }
    }
  }
  return st->cpcp_failed == 0u;
}

bool cdclt_load_prob_bytes(CdclTState * st, const u8 * prob_ptr, u64 prob_len,
                           const u8 * annot_ptr, u64 annot_len) {
  if (st == nullptr || prob_ptr == nullptr || prob_len < 64ULL) { return false; }
  if (cd_rd32(prob_ptr, 0ULL) != 0x31435043u || cd_rd32(prob_ptr, 4ULL) != 1u) { return false; }
  u32 ns  = cd_rd32(prob_ptr, 8ULL);  u32 nsy = cd_rd32(prob_ptr, 12ULL);
  u32 nn  = cd_rd32(prob_ptr, 16ULL); u32 np  = cd_rd32(prob_ptr, 20ULL);
  u32 nl  = cd_rd32(prob_ptr, 24ULL); u32 na  = cd_rd32(prob_ptr, 28ULL);
  u32 nlm = cd_rd32(prob_ptr, 32ULL); u32 ndt = cd_rd32(prob_ptr, 36ULL);
  u64 off_sorts = 64ULL;
  u64 off_syms  = off_sorts + static_cast<u64>(ns) * 16ULL;
  u64 off_nodes = off_syms  + static_cast<u64>(nsy) * 16ULL;
  u64 off_pool  = off_nodes + static_cast<u64>(nn) * 16ULL;
  u64 off_lits  = off_pool  + cd_align8(static_cast<u64>(np) * 4ULL);
  u64 off_asrt  = off_lits  + static_cast<u64>(nl) * 8ULL;
  u64 off_lem   = off_asrt  + cd_align8(static_cast<u64>(na) * 4ULL);
  u64 off_dt    = off_lem   + cd_align8(static_cast<u64>(nlm) * 4ULL);
  u64 tot       = off_dt    + cd_align8(static_cast<u64>(ndt) * 4ULL);
  if (tot != prob_len || cd_rd32(prob_ptr, 40ULL) != static_cast<u32>(tot) || nlm != 0u) {
    return false;
  }
  DagView * d = st->dag;
  if (ns + 2u > d->cap_sorts) { return false; }
  if (nsy + 8u > d->cap_syms) {
    u32 ncs = nsy + 16u;
    SymRec * nsy_arr = reinterpret_cast<SymRec *>(
        st->arena.alloc_bytes(static_cast<u64>(ncs) * sizeof(SymRec), 8ULL));
    if (nsy_arr == nullptr) { return false; }
    d->syms = nsy_arr; d->cap_syms = ncs;
  }
  if ((nn + 64u > d->cap_nodes || np + 256u > d->cap_pool) &&
      !cdclt_ensure_dag(st, (nn + 64u > d->n_nodes) ? (nn + 64u - d->n_nodes) : 64u,
                        (np + 256u > d->n_pool) ? (np + 256u - d->n_pool) : 256u)) {
    return false;
  }
  st->cpcp_mode = 1u; st->cpcp_failed = 0u; st->cpcp_unprovable = 0u; st->saw_top_false = 0u;
  st->top_false_steps = 0u; st->top_false_words = 0u;
  st->annot_ptr = annot_ptr; st->annot_len = annot_len;
  st->cap_base_cl = na * 4u + 1024u;
  st->cap_base_lits = na * 16u + 4096u;
  st->n_base_cl = 0u; st->n_base_lits = 0u;
  st->base_lits = reinterpret_cast<i32 *>(st->arena.alloc_bytes(st->cap_base_lits * 4ULL, 4ULL));
  st->base_offs = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->base_lens = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->base_step = reinterpret_cast<u32 *>(st->arena.alloc_bytes(st->cap_base_cl * 4ULL, 4ULL));
  st->not_alias_var = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes(st->eg->cap_dag_terms * 4ULL, 4ULL));
  st->var_fact_step = reinterpret_cast<u32 *>(
    st->arena.alloc_bytes((st->cap_vars + 2u) * 4ULL, 4ULL));
  st->prob_lits = reinterpret_cast<u64 *>(st->arena.alloc_bytes((nl + 1u) * 8ULL, 8ULL));
  st->prob_asserts = reinterpret_cast<u32 *>(st->arena.alloc_bytes((na + 1u) * 4ULL, 4ULL));
  st->prob_dt = reinterpret_cast<u32 *>(st->arena.alloc_bytes((ndt + 1u) * 4ULL, 4ULL));
  u8 * has_var = st->arena.alloc_bytes(nn + 2u, 1ULL);
  if (st->base_lits == nullptr || st->base_offs == nullptr || st->base_lens == nullptr ||
      st->base_step == nullptr ||
      st->not_alias_var == nullptr || st->var_fact_step == nullptr || st->prob_lits == nullptr ||
      st->prob_asserts == nullptr || st->prob_dt == nullptr || has_var == nullptr) {
    return false;
  }
  for (u32 v = 0u; v <= st->cap_vars + 1u; v = v + 1u) { st->var_fact_step[v] = CPC_NONE_ID; }
  for (u32 i = 0u; i <= d->hc_mask; i = i + 1u) { d->hc_slots[i] = CPC_NONE_ID; }
  u32 bsort = CPC_NONE_ID; bool has_arr = false; bool has_q_nd = false; u32 n_arr_ops = 0u;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    u64 ro = off_sorts + static_cast<u64>(i) * 16ULL;
    d->sorts[i].self = cd_rd32(prob_ptr, ro); d->sorts[i].kind = cd_rd32(prob_ptr, ro + 4ULL);
    d->sorts[i].a = cd_rd32(prob_ptr, ro + 8ULL); d->sorts[i].b = cd_rd32(prob_ptr, ro + 12ULL);
    if (d->sorts[i].kind == SORT_BOOL && bsort == CPC_NONE_ID) { bsort = i; }
    if (d->sorts[i].kind == SORT_ARRAY) { has_arr = true; }
  }
  d->n_sorts = ns;
  d->bool_sort = (bsort != CPC_NONE_ID) ? bsort : dag_add_sort(d, SORT_BOOL, 0u, 0u);
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    u64 ro = off_syms + static_cast<u64>(i) * 16ULL;
    d->syms[i].self = cd_rd32(prob_ptr, ro); d->syms[i].kind_arity = cd_rd32(prob_ptr, ro + 4ULL);
    d->syms[i].ret_sort = cd_rd32(prob_ptr, ro + 8ULL);
    d->syms[i].pool_off = cd_rd32(prob_ptr, ro + 12ULL);
  }
  d->n_syms = nsy; st->orig_n_syms = nsy;
  for (u32 i = 0u; i < np; i = i + 1u) { d->pool[i] = cd_rd32(prob_ptr, off_pool + i * 4ULL); }
  d->n_pool = np;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    u64 ro = off_nodes + static_cast<u64>(i) * 16ULL;
    d->nodes[i].a0 = cd_rd32(prob_ptr, ro); d->nodes[i].a1 = cd_rd32(prob_ptr, ro + 4ULL);
    d->nodes[i].op_ar = cd_rd32(prob_ptr, ro + 8ULL);
    d->nodes[i].sort_id = cd_rd32(prob_ptr, ro + 12ULL);
    u32 nop_i = node_op(d->nodes[i]);
    if (nop_i == OP_FORALL || nop_i == OP_EXISTS) { has_q_nd = true; }
    if (nop_i == OP_ARRAY_SELECT || nop_i == OP_ARRAY_STORE || nop_i == OP_ARRAY_CONST) {
      n_arr_ops = n_arr_ops + 1u;
    }
    u32 sl = static_cast<u32>(cd_dag_hash(d, d->nodes[i].a0, d->nodes[i].a1,
                                          d->nodes[i].op_ar, d->nodes[i].sort_id)) & d->hc_mask;
    while (d->hc_slots[sl] != CPC_NONE_ID) { sl = (sl + 1u) & d->hc_mask; }
    d->hc_slots[sl] = i;
  }
  d->n_nodes = nn; st->orig_n_nodes = nn;
  d->true_term = dag_mk_node(d, OP_BOOL_TRUE, AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  if (d->true_term == CPC_NONE_ID || d->false_term == CPC_NONE_ID || !cd_is_supported_prob(d, nn)) {
    return false;
  }
  st->n_prob_lits = nl; st->orig_n_prob_asserts = na; st->n_prob_dt = ndt;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    st->prob_lits[i] = cd_rd64(prob_ptr, off_lits + i * 8ULL);
  }
  for (u32 i = 0u; i < na; i = i + 1u) {
    st->prob_asserts[i] = cd_rd32(prob_ptr, off_asrt + i * 4ULL);
  }
  for (u32 i = 0u; i < ndt; i = i + 1u) { st->prob_dt[i] = cd_rd32(prob_ptr, off_dt + i * 4ULL); }
  if (st->eg->cap_terms > 512u) {
    u32 ct = st->eg->cap_terms; u32 cdg = d->cap_nodes; u32 ml = st->max_levels;
    if (has_q_nd) {
      u32 cem = (ct * 2u > 4096u) ? 4096u : ((ct * 2u > 1024u) ? (ct * 2u) : 1024u);
      if (!ematch_init(st->em, &st->arena, ct * 2u, 512u, cem, cdg)) { return false; }
    }
    if (ndt > 0u || has_q_nd) {
      if (!dtq_init(st->dq, &st->arena, ct, cdg, ml)) { return false; }
      st->dq->dag = d;
    }
    if (has_arr && n_arr_ops * 4u + 16u > 64u) {
      u32 cap_arr = (n_arr_ops * 4u + 64u < ct) ? (n_arr_ops * 4u + 64u) : ct;
      if (!arr_init(st->at, &st->arena, d, cap_arr, ml)) { return false; }
    }
  }
  if (ndt > 0u && !dt_load_prob_table(st->dq, d, st->prob_dt, ndt)) { return false; }
  if (!cd_import_ground_nodes(st, nn, has_var)) { return false; }
  if (st->at != nullptr) {
    if (!arr_import_dag(st->at, st->eg)) { return false; }
    pf_sync_from_egraph(st->pf, st->eg);
    if (arr_num_pending_lemmas(st->at) > 0u) { cdclt_cpcp_flush_arr(st); }
  }
  return cd_encode_prob_asserts(st);
}

extern \"C\" u32 sundance_cdclt_load_prob_bytes(u64 st_h, const u8 * prob_ptr, u64 prob_len,
                                                 const u8 * annot_ptr, u64 annot_len) {
  return cdclt_load_prob_bytes(reinterpret_cast<CdclTState *>(st_h),
                               prob_ptr, prob_len, annot_ptr, annot_len) ? 1u : 0u;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_lrat "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

struct CdLratSt {
  ArenaBump * ab;
  u32 mv, nc, next_cid, max_cl, pool_len, pool_cap, trail_len, qhead, dec_lvl, lrn_len;
  u32 act_inc, rst_lim, confl_rst, oom, heap_sz, stamp_gen;
  u32 * cl_off, * cl_len, * var_lvl, * var_rsn, * w_head, * w_next, * var_act;
  u32 * dec_heap, * dec_pos, * seen_st, * res_st;
  i32 * lit_pool, * trail, * learned;
  i8  * vals, * saved_phase;
  u8  * prf_out;
  u64 prf_pos, prf_cap;
};

static inline void cl_wr32(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
}
static inline u32 cd_abs(i32 x) { return static_cast<u32>((x > 0) ? x : -x); }
static inline u32 cl_lit_wl(i32 l) { return (cd_abs(l) << 1u) | ((l < 0) ? 1u : 0u); }
static inline void cl_watch_link(CdLratSt * g, u32 cid, u32 slot, i32 l) {
  u32 wl = cl_lit_wl(l); u32 entry = (cid << 1u) | slot;
  g->w_next[entry] = g->w_head[wl]; g->w_head[wl] = entry;
}
static inline void cl_emit_b(CdLratSt * g, u8 b) {
  if (g->oom != 0u) { return; }
  if (g->prf_pos >= g->prf_cap) {
    u64 ncap = (g->prf_cap < 4096ULL) ? 4096ULL : (g->prf_cap * 2ULL);
    u8 * nb = g->ab->alloc_bytes(ncap, 1ULL);
    if (nb == nullptr) { g->oom = 1u; return; }
    for (u64 i = 0ULL; i < g->prf_pos; i = i + 1ULL) { nb[i] = g->prf_out[i]; }
    g->prf_out = nb; g->prf_cap = ncap;
  }
  g->prf_out[g->prf_pos] = b; g->prf_pos = g->prf_pos + 1ULL;
}
static inline void cl_emit_leb(CdLratSt * g, u64 v) {
  while (v >= 128ULL) { cl_emit_b(g, static_cast<u8>((v & 127ULL) | 128ULL)); v = v >> 7ULL; }
  cl_emit_b(g, static_cast<u8>(v));
}
static inline void cl_emit_lit(CdLratSt * g, i32 l) {
  if (l > 0) { cl_emit_leb(g, static_cast<u64>(static_cast<u32>(l)) << 1ULL); }
  else { cl_emit_leb(g, (static_cast<u64>(static_cast<u32>(-l)) << 1ULL) | 1ULL); }
}
static inline i8 cl_val(const CdLratSt * g, i32 l) {
  i8 v = g->vals[cd_abs(l)]; return (l > 0) ? v : static_cast<i8>(-v);
}
static inline void cl_assign(CdLratSt * g, i32 l, u32 lvl, u32 rsn) {
  u32 v = cd_abs(l); g->vals[v] = (l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
  g->var_lvl[v] = lvl; g->var_rsn[v] = rsn;
  g->trail[g->trail_len] = l; g->trail_len = g->trail_len + 1u;
}
static inline bool cl_heap_gt(const CdLratSt * g, u32 u, u32 v) {
  return (g->var_act[u] > g->var_act[v]) || (g->var_act[u] == g->var_act[v] && u < v);
}
static inline void cl_heap_up(CdLratSt * g, u32 idx) {
  u32 v = g->dec_heap[idx];
  while (idx > 1u) {
    u32 p = idx >> 1u; u32 pv = g->dec_heap[p];
    if (!cl_heap_gt(g, v, pv)) { break; }
    g->dec_heap[idx] = pv; g->dec_pos[pv] = idx; idx = p;
  }
  g->dec_heap[idx] = v; g->dec_pos[v] = idx;
}
static inline void cl_heap_down(CdLratSt * g, u32 idx) {
  u32 v = g->dec_heap[idx];
  while ((idx << 1u) <= g->heap_sz) {
    u32 c = idx << 1u; u32 rc = c + 1u;
    if (rc <= g->heap_sz && cl_heap_gt(g, g->dec_heap[rc], g->dec_heap[c])) { c = rc; }
    u32 cv = g->dec_heap[c];
    if (!cl_heap_gt(g, cv, v)) { break; }
    g->dec_heap[idx] = cv; g->dec_pos[cv] = idx; idx = c;
  }
  g->dec_heap[idx] = v; g->dec_pos[v] = idx;
}
static inline void cl_heap_insert(CdLratSt * g, u32 v) {
  if (v == 0u || v > g->mv || g->dec_pos[v] != 0u) { return; }
  g->heap_sz = g->heap_sz + 1u;
  g->dec_heap[g->heap_sz] = v; g->dec_pos[v] = g->heap_sz;
  cl_heap_up(g, g->heap_sz);
}
static inline u32 cl_heap_pop(CdLratSt * g) {
  while (g->heap_sz > 0u) {
    u32 top = g->dec_heap[1u]; u32 last = g->dec_heap[g->heap_sz];
    g->dec_pos[top] = 0u; g->heap_sz = g->heap_sz - 1u;
    if (g->heap_sz > 0u) {
      g->dec_heap[1u] = last; g->dec_pos[last] = 1u; cl_heap_down(g, 1u);
    }
    if (g->vals[top] == static_cast<i8>(0)) { return top; }
  }
  return 0u;
}
static inline void cl_rescale_act(CdLratSt * g) {
  for (u32 v = 1u; v <= g->mv; v = v + 1u) { g->var_act[v] = g->var_act[v] >> 1u; }
  g->act_inc = g->act_inc >> 1u; if (g->act_inc == 0u) { g->act_inc = 1u; }
  u32 idx = g->heap_sz >> 1u;
  while (idx > 0u) { cl_heap_down(g, idx); idx = idx - 1u; }
}
static inline void cl_bump_act(CdLratSt * g, u32 v) {
  if (v == 0u || v > g->mv) { return; }
  g->var_act[v] = g->var_act[v] + g->act_inc;
  if (g->var_act[v] > 0x40000000u) { cl_rescale_act(g); }
  else if (g->dec_pos[v] != 0u) { cl_heap_up(g, g->dec_pos[v]); }
}

static bool cl_ensure_clause_pool(CdLratSt * g, u32 need_lits) {
  if (g->next_cid >= g->max_cl) {
    u32 ncap = g->max_cl * 2u;
    u32 * no = reinterpret_cast<u32 *>(g->ab->alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nl = reinterpret_cast<u32 *>(g->ab->alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    u32 * nw = reinterpret_cast<u32 *>(g->ab->alloc_bytes(static_cast<u64>(ncap) * 8ULL, 4ULL));
    if (no == nullptr || nl == nullptr || nw == nullptr) { return false; }
    for (u32 i = 0u; i < g->next_cid; i = i + 1u) { no[i] = g->cl_off[i]; nl[i] = g->cl_len[i]; }
    for (u32 i = 0u; i < g->next_cid * 2u; i = i + 1u) { nw[i] = g->w_next[i]; }
    g->cl_off = no; g->cl_len = nl; g->w_next = nw; g->max_cl = ncap;
  }
  if (need_lits > g->pool_cap - g->pool_len) {
    u32 want = g->pool_len + need_lits;
    u32 ncap = g->pool_cap * 2u;
    while (ncap < want && ncap < 0x40000000u) { ncap = ncap << 1u; }
    if (ncap < want) { return false; }
    i32 * np = reinterpret_cast<i32 *>(g->ab->alloc_bytes(static_cast<u64>(ncap) * 4ULL, 4ULL));
    if (np == nullptr) { return false; }
    for (u32 i = 0u; i < g->pool_len; i = i + 1u) { np[i] = g->lit_pool[i]; }
    g->lit_pool = np; g->pool_cap = ncap;
  }
  return true;
}

static u32 cl_bcp_2wl(CdLratSt * g) {
  while (g->qhead < g->trail_len) {
    i32 p = g->trail[g->qhead]; g->qhead = g->qhead + 1u;
    u32 false_wl = cl_lit_wl(-p); u32 cur = g->w_head[false_wl]; u32 prev = CPC_NONE_ID;
    while (cur != CPC_NONE_ID) {
      u32 nxt = g->w_next[cur]; u32 cid = cur >> 1u; u32 slot = cur & 1u;
      u32 off = g->cl_off[cid]; u32 len = g->cl_len[cid];
      i32 other = g->lit_pool[off + (slot ^ 1u)]; i8 oval = cl_val(g, other);
      if (oval > static_cast<i8>(0)) { prev = cur; cur = nxt; continue; }
      u32 rep = 0u;
      for (u32 k = 2u; k < len; k = k + 1u) {
        if (cl_val(g, g->lit_pool[off + k]) >= static_cast<i8>(0)) { rep = k; break; }
      }
      if (rep != 0u) {
        if (prev == CPC_NONE_ID) { g->w_head[false_wl] = nxt; } else { g->w_next[prev] = nxt; }
        i32 nl = g->lit_pool[off + rep];
        g->lit_pool[off + rep] = g->lit_pool[off + slot]; g->lit_pool[off + slot] = nl;
        cl_watch_link(g, cid, slot, nl); cur = nxt; continue;
      }
      prev = cur;
      if (oval < static_cast<i8>(0)) { return cid; }
      cl_assign(g, other, g->dec_lvl, cid); cur = nxt;
    }
  }
  return 0u;
}

static bool cl_analyze(CdLratSt * g, u32 confl_cid) {
  g->stamp_gen = g->stamp_gen + 1u;
  if (g->stamp_gen == 0u) {
    for (u32 v = 1u; v <= g->mv; v = v + 1u) { g->seen_st[v] = 0u; g->res_st[v] = 0u; }
    g->stamp_gen = 1u;
  }
  u32 sg = g->stamp_gen;
  u32 coff = g->cl_off[confl_cid]; u32 clen = g->cl_len[confl_cid];
  if (g->dec_lvl == 0u) {
    for (u32 k = 0u; k < clen; k = k + 1u) { g->seen_st[cd_abs(g->lit_pool[coff + k])] = sg; }
    u32 ti = g->trail_len;
    while (ti > 0u) {
      ti = ti - 1u; u32 v = cd_abs(g->trail[ti]); u32 rsn = g->var_rsn[v];
      if (g->seen_st[v] == sg && rsn != 0u) {
        u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
        for (u32 j = 0u; j < rl; j = j + 1u) { g->seen_st[cd_abs(g->lit_pool[ro + j])] = sg; }
      }
    }
    cl_emit_b(g, 97u); cl_emit_leb(g, static_cast<u64>(g->next_cid) << 1ULL); cl_emit_b(g, 0u);
    for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
      u32 v = cd_abs(g->trail[t]);
      if (g->seen_st[v] == sg && g->var_rsn[v] != 0u) {
        cl_emit_leb(g, static_cast<u64>(g->var_rsn[v]) << 1ULL);
      }
    }
    cl_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); cl_emit_b(g, 0u);
    g->next_cid = g->next_cid + 1u;
    return g->oom == 0u;
  }
  u32 open_d = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = cd_abs(g->lit_pool[coff + k]);
    if (g->seen_st[v] != sg) {
      g->seen_st[v] = sg; cl_bump_act(g, v);
      if (g->var_lvl[v] == g->dec_lvl) { open_d += 1u; }
    }
  }
  i32 uip = 0; u32 ti = g->trail_len;
  while (ti > 0u) {
    ti = ti - 1u; i32 tl = g->trail[ti]; u32 v = cd_abs(tl);
    if (g->seen_st[v] != sg || g->var_lvl[v] != g->dec_lvl) { continue; }
    if (open_d <= 1u) { uip = tl; break; }
    g->res_st[v] = sg; open_d = open_d - 1u; u32 rsn = g->var_rsn[v];
    if (rsn != 0u) {
      u32 ro = g->cl_off[rsn]; u32 rl = g->cl_len[rsn];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = cd_abs(g->lit_pool[ro + j]);
        if (g->seen_st[qv] != sg) {
          g->seen_st[qv] = sg; cl_bump_act(g, qv);
          if (g->var_lvl[qv] == g->dec_lvl) { open_d = open_d + 1u; }
        }
      }
    }
  }
  if (uip == 0) { return false; }
  g->act_inc = g->act_inc + (g->act_inc >> 4u) + 1u;
  if (g->act_inc > 0x40000000u) { cl_rescale_act(g); }
  g->confl_rst = g->confl_rst + 1u;
  u32 zt = g->trail_len;
  while (zt > 0u) {
    zt = zt - 1u; u32 v = cd_abs(g->trail[zt]);
    if (g->var_lvl[v] == 0u && g->seen_st[v] == sg && g->var_rsn[v] != 0u) {
      u32 ro = g->cl_off[g->var_rsn[v]]; u32 rl = g->cl_len[g->var_rsn[v]];
      for (u32 j = 0u; j < rl; j = j + 1u) {
        u32 qv = cd_abs(g->lit_pool[ro + j]);
        if (g->var_lvl[qv] == 0u) { g->seen_st[qv] = sg; }
      }
    }
  }
  g->learned[0] = -uip; g->lrn_len = 1u; u32 bt = 0u; u32 bt_idx = 1u;
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    i32 tl = g->trail[t]; u32 v = cd_abs(tl); u32 lv = g->var_lvl[v];
    if (g->seen_st[v] == sg && lv > 0u && lv < g->dec_lvl) {
      u32 pos = g->lrn_len;
      g->learned[pos] = -tl; g->lrn_len = pos + 1u;
      if (lv > bt) { bt = lv; bt_idx = pos; }
    }
  }
  if (g->lrn_len >= 2u && bt_idx > 1u) {
    i32 tmp = g->learned[1u]; g->learned[1u] = g->learned[bt_idx]; g->learned[bt_idx] = tmp;
  }
  if (!cl_ensure_clause_pool(g, g->lrn_len)) { return false; }
  u32 ncid = g->next_cid; g->next_cid = ncid + 1u;
  cl_emit_b(g, 97u); cl_emit_leb(g, static_cast<u64>(ncid) << 1ULL);
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { cl_emit_lit(g, g->learned[j]); }
  cl_emit_b(g, 0u);
  for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
    u32 v = cd_abs(g->trail[t]); u32 rsn = g->var_rsn[v];
    if (rsn != 0u && ((g->var_lvl[v] == 0u && g->seen_st[v] == sg) ||
                      (g->var_lvl[v] == g->dec_lvl && g->res_st[v] == sg))) {
      cl_emit_leb(g, static_cast<u64>(rsn) << 1ULL);
    }
  }
  cl_emit_leb(g, static_cast<u64>(confl_cid) << 1ULL); cl_emit_b(g, 0u);
  if (g->oom != 0u) { return false; }
  u32 loff = g->pool_len;
  g->cl_off[ncid] = loff; g->cl_len[ncid] = g->lrn_len;
  for (u32 j = 0u; j < g->lrn_len; j = j + 1u) { g->lit_pool[loff + j] = g->learned[j]; }
  g->pool_len = loff + g->lrn_len;
  if (g->lrn_len >= 2u) {
    cl_watch_link(g, ncid, 0u, g->lit_pool[loff]);
    cl_watch_link(g, ncid, 1u, g->lit_pool[loff + 1u]);
  }
  while (g->trail_len > 0u) {
    i32 last_l = g->trail[g->trail_len - 1u]; u32 tv = cd_abs(last_l);
    if (g->var_lvl[tv] <= bt) { break; }
    g->saved_phase[tv] = (last_l > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    g->vals[tv] = static_cast<i8>(0); g->var_lvl[tv] = 0u; g->var_rsn[tv] = 0u;
    cl_heap_insert(g, tv);
    g->trail_len = g->trail_len - 1u;
  }
  if (g->qhead > g->trail_len) { g->qhead = g->trail_len; }
  g->dec_lvl = bt; cl_assign(g, -uip, bt, ncid);
  return true;
}

static u64 cd_put_dec(u8 * dst, u64 cap, u64 pos, u32 val) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u32 div = 1u;
  while (val / 10u >= div) { div = div * 10u; }
  while (div > 0u) {
    u32 d = val / div;
    if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    dst[pos] = static_cast<u8>(48u + d); pos = pos + 1ULL; val = val - d * div; div = div / 10u;
  }
  return pos;
}

static u64 cd_write_dimacs(const CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = cd_put_dec(dst, cap, 6ULL, st->n_vars);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = cd_put_dec(dst, cap, pos + 1ULL, st->n_base_cl);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < st->n_base_cl; ci = ci + 1u) {
    u32 off = st->base_offs[ci]; u32 len = st->base_lens[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      i32 l = st->base_lits[off + j];
      if (l < 0) { if (pos >= cap) { return 0ULL; } dst[pos] = 45u; pos = pos + 1ULL; l = -l; }
      pos = cd_put_dec(dst, cap, pos, static_cast<u32>(l));
      if (pos + 1ULL >= cap) { return 0ULL; }
      dst[pos] = 32u; pos = pos + 1ULL;
    }
    if (pos + 2ULL > cap) { return 0ULL; }
    dst[pos] = 48u; dst[pos + 1ULL] = 10u; pos = pos + 2ULL;
  }
  return pos;
}

static u32 cd_scan_max_depth(const u32 * sw, u32 n_steps, u32 n_words) {
  u32 max_d = 0u; u32 dcur = 0u; u32 pw = 0u;
  for (u32 si = 0u; si < n_steps && pw + 4u <= n_words; si = si + 1u) {
    u32 sop = sw[pw] & 0xFFFFu;
    pw = pw + 4u + sw[pw + 2u] + sw[pw + 3u];
    if (sop == STEP_PUSH) { dcur = dcur + 1u; if (dcur > max_d) { max_d = dcur; } }
    else if (sop == STEP_POP && dcur > 0u) { dcur = dcur - 1u; }
  }
  return max_d;
}

static u64 cd_format_lrat_cpcp(CdclTState * st, const CdLratSt * g, u8 * out_cert, u64 out_cap) {
  u32 mv = st->n_vars;
  u64 lm_off = (static_cast<u64>(st->n_aux_bytes) + 7ULL) & (~7ULL);
  u64 dm_off = (lm_off + static_cast<u64>(mv) * 8ULL + 7ULL) & (~7ULL);
  u32 n_prior = st->n_steps;
  u32 n_prem = st->n_base_cl;
  u32 final_sw = st->n_step_words + 4u + n_prem + 6u;
  u64 c_ax = (64ULL + static_cast<u64>(final_sw) * 4ULL + 7ULL) & (~7ULL);
  if (c_ax + dm_off + 32ULL >= out_cap) { return 0ULL; }
  u64 dm_len = cd_write_dimacs(st, out_cert + c_ax + dm_off, out_cap - (c_ax + dm_off));
  if (dm_len == 0ULL) { return 0ULL; }
  u64 lr_off = (dm_off + dm_len + 7ULL) & (~7ULL);
  u64 aux_tot = (lr_off + g->prf_pos + 7ULL) & (~7ULL);
  u64 c_tot = (c_ax + aux_tot + 7ULL) & (~7ULL);
  if (c_tot > out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < c_ax + dm_off; z = z + 1ULL) { out_cert[z] = 0u; }
  for (u64 z = c_ax + dm_off + dm_len; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
  u32 max_d = cd_scan_max_depth(st->step_words, n_prior, st->n_step_words);
  cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
  cl_wr32(out_cert, 28ULL, n_prior + 1u);  cl_wr32(out_cert, 32ULL, final_sw);
  cl_wr32(out_cert, 36ULL, max_d);
  cl_wr32(out_cert, 40ULL, 65536u);        cl_wr32(out_cert, 44ULL, static_cast<u32>(aux_tot));
  for (u32 i = 0u; i < st->n_step_words; i = i + 1u) {
    cl_wr32(out_cert, 64ULL + i * 4ULL, st->step_words[i]);
  }
  u64 ls = 64ULL + static_cast<u64>(st->n_step_words) * 4ULL;
  cl_wr32(out_cert, ls, STEP_SUB_LRAT); cl_wr32(out_cert, ls + 4ULL, st->dag->false_term);
  cl_wr32(out_cert, ls + 8ULL, n_prem); cl_wr32(out_cert, ls + 12ULL, 6u);
  for (u32 p = 0u; p < n_prem; p = p + 1u) {
    u32 sp = (st->base_step[p] < n_prior) ? st->base_step[p] : 0u;
    cl_wr32(out_cert, ls + 16ULL + p * 4ULL, sp);
  }
  u64 la = ls + 16ULL + static_cast<u64>(n_prem) * 4ULL;
  cl_wr32(out_cert, la, static_cast<u32>(lm_off));      cl_wr32(out_cert, la + 4ULL, mv);
  cl_wr32(out_cert, la + 8ULL, static_cast<u32>(dm_off));
  cl_wr32(out_cert, la + 12ULL, static_cast<u32>(dm_len));
  cl_wr32(out_cert, la + 16ULL, static_cast<u32>(lr_off));
  cl_wr32(out_cert, la + 20ULL, static_cast<u32>(g->prf_pos));
  for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
  for (u32 v = 1u; v <= mv; v = v + 1u) {
    u64 lo = c_ax + lm_off + static_cast<u64>(v - 1u) * 8ULL;
    u32 mt = (st->atoms[v].term_id < st->dag->n_nodes) ? st->atoms[v].term_id : st->dag->false_term;
    cl_wr32(out_cert, lo, v); cl_wr32(out_cert, lo + 4ULL, mt);
  }
  for (u64 b = 0ULL; b < g->prf_pos; b = b + 1ULL) { out_cert[c_ax + lr_off + b] = g->prf_out[b]; }
  st->n_steps = n_prior + 1u;
  return c_tot;
}

u64 cd_emit_unsat_cpcp(CdclTState * st, u8 * out_cert, u64 out_cap) {
  if (st->cpcp_failed != 0u) { return 0ULL; }
  if (st->saw_top_false != 0u) {
    u32 ns_f = st->top_false_steps; u32 nw_f = st->top_false_words;
    u64 c_ax = (64ULL + static_cast<u64>(nw_f) * 4ULL + 7ULL) & (~7ULL);
    u64 c_tot = (c_ax + static_cast<u64>(st->n_aux_bytes) + 7ULL) & (~7ULL);
    if (c_tot > out_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { out_cert[z] = 0u; }
    u32 max_d = cd_scan_max_depth(st->step_words, ns_f, nw_f);
    cl_wr32(out_cert, 0ULL, CPC_CERT_MAGIC); cl_wr32(out_cert, 4ULL, CPC_WIRE_VERSION);
    cl_wr32(out_cert, 28ULL, ns_f);          cl_wr32(out_cert, 32ULL, nw_f);
    cl_wr32(out_cert, 36ULL, max_d);
    cl_wr32(out_cert, 40ULL, 65536u);        cl_wr32(out_cert, 44ULL, st->n_aux_bytes);
    for (u32 i = 0u; i < nw_f; i = i + 1u) {
      cl_wr32(out_cert, 64ULL + i * 4ULL, st->step_words[i]);
    }
    for (u32 b = 0u; b < st->n_aux_bytes; b = b + 1u) { out_cert[c_ax + b] = st->aux_bytes[b]; }
    st->n_steps = ns_f;
    return c_tot;
  }
  if (st->cpcp_unprovable != 0u) { return 0ULL; }
  u32 mv = st->n_vars;
  if (st->n_base_cl == 0u) { return 0ULL; }
  u32 max_cl = st->n_base_cl * 2u + 2048u;
  u32 pool_cap = st->n_base_lits * 2u + 8192u;
  u64 prf_cap = static_cast<u64>(st->n_base_lits) * 4ULL + 32768ULL;
  CdLratSt * g = reinterpret_cast<CdLratSt *>(st->arena.alloc_bytes(sizeof(CdLratSt), 8ULL));
  if (g == nullptr) { return 0ULL; }
  g->ab          = &st->arena;
  g->vals        = reinterpret_cast<i8 *>(st->arena.alloc_bytes(mv + 2u, 1ULL));
  g->saved_phase = reinterpret_cast<i8 *>(st->arena.alloc_bytes(mv + 2u, 1ULL));
  g->seen_st     = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->res_st      = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->var_lvl     = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->var_rsn     = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->var_act     = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->dec_heap    = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->dec_pos     = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->w_head      = reinterpret_cast<u32 *>(st->arena.alloc_bytes((mv + 2u) * 8ULL, 4ULL));
  g->w_next      = reinterpret_cast<u32 *>(st->arena.alloc_bytes(max_cl * 8ULL, 4ULL));
  g->trail       = reinterpret_cast<i32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->learned     = reinterpret_cast<i32 *>(st->arena.alloc_bytes((mv + 2u) * 4ULL, 4ULL));
  g->cl_off      = reinterpret_cast<u32 *>(st->arena.alloc_bytes(max_cl * 4ULL, 4ULL));
  g->cl_len      = reinterpret_cast<u32 *>(st->arena.alloc_bytes(max_cl * 4ULL, 4ULL));
  g->lit_pool    = reinterpret_cast<i32 *>(st->arena.alloc_bytes(pool_cap * 4ULL, 4ULL));
  g->prf_out     = st->arena.alloc_bytes(prf_cap, 1ULL);
  if (g->vals == nullptr || g->saved_phase == nullptr || g->seen_st == nullptr ||
      g->res_st == nullptr || g->var_lvl == nullptr || g->var_rsn == nullptr ||
      g->var_act == nullptr || g->dec_heap == nullptr || g->dec_pos == nullptr ||
      g->w_head == nullptr || g->w_next == nullptr || g->trail == nullptr ||
      g->learned == nullptr || g->cl_off == nullptr || g->cl_len == nullptr ||
      g->lit_pool == nullptr || g->prf_out == nullptr) { return 0ULL; }
  for (u32 i = 0u; i < (mv + 2u) * 2u; i = i + 1u) { g->w_head[i] = CPC_NONE_ID; }
  g->mv = mv; g->nc = st->n_base_cl; g->next_cid = st->n_base_cl + 1u;
  g->max_cl = max_cl; g->pool_cap = pool_cap; g->prf_cap = prf_cap;
  g->pool_len = 0u; g->trail_len = 0u; g->qhead = 0u; g->dec_lvl = 0u;
  g->act_inc = 1024u; g->rst_lim = 128u; g->confl_rst = 0u; g->prf_pos = 0ULL; g->oom = 0u;
  g->heap_sz = 0u; g->stamp_gen = 1u;
  for (u32 v = 1u; v <= mv; v = v + 1u) { cl_heap_insert(g, v); }
  u32 lvl0_confl = 0u;
  for (u32 ci = 0u; ci < st->n_base_cl && lvl0_confl == 0u; ci = ci + 1u) {
    u32 cid = ci + 1u; u32 len = st->base_lens[ci]; u32 off = st->base_offs[ci];
    u32 po = g->pool_len; u32 w = 0u; bool taut = false;
    for (u32 k = 0u; k < len; k = k + 1u) {
      i32 l = st->base_lits[off + k]; if (l == 0) { continue; }
      bool dup = false;
      for (u32 j = 0u; j < w; j = j + 1u) {
        if (g->lit_pool[po + j] == -l) { taut = true; break; }
        if (g->lit_pool[po + j] == l) { dup = true; break; }
      }
      if (taut) { break; }
      if (!dup) { g->lit_pool[po + w] = l; w = w + 1u; }
    }
    if (taut) { g->cl_off[cid] = po; g->cl_len[cid] = 0u; continue; }
    g->cl_off[cid] = po; g->cl_len[cid] = w; g->pool_len = po + w;
    if (w == 0u) { lvl0_confl = cid; break; }
    if (w == 1u) {
      i32 l0 = g->lit_pool[po]; i8 v0 = cl_val(g, l0);
      if (v0 == static_cast<i8>(0)) { cl_assign(g, l0, 0u, cid); }
      else if (v0 < static_cast<i8>(0)) { lvl0_confl = cid; }
      continue;
    }
    for (u32 pos = 0u; pos < 2u; pos = pos + 1u) {
      if (cl_val(g, g->lit_pool[po + pos]) >= static_cast<i8>(0)) { continue; }
      for (u32 j = pos + 1u; j < w; j = j + 1u) {
        if (cl_val(g, g->lit_pool[po + j]) >= static_cast<i8>(0)) {
          i32 tmp = g->lit_pool[po + pos];
          g->lit_pool[po + pos] = g->lit_pool[po + j]; g->lit_pool[po + j] = tmp; break;
        }
      }
    }
    cl_watch_link(g, cid, 0u, g->lit_pool[po]); cl_watch_link(g, cid, 1u, g->lit_pool[po + 1u]);
    i8 v0 = cl_val(g, g->lit_pool[po]); i8 v1 = cl_val(g, g->lit_pool[po + 1u]);
    if (v0 < static_cast<i8>(0)) { lvl0_confl = cid; }
    else if (v1 < static_cast<i8>(0) && v0 == static_cast<i8>(0)) {
      cl_assign(g, g->lit_pool[po], 0u, cid);
    }
  }
  bool solved = (lvl0_confl != 0u) && cl_analyze(g, lvl0_confl);
  u32 confl_cnt = 0u; u32 lrst_cnt = 1u; g->rst_lim = 64u;
  for (u64 step = 0ULL; !solved && confl_cnt < 2000000u && step < 200000000ULL;
       step = step + 1ULL) {
    u32 confl = cl_bcp_2wl(g);
    if (confl != 0u) {
      confl_cnt = confl_cnt + 1u;
      bool lvl0 = (g->dec_lvl == 0u);
      if (!cl_analyze(g, confl)) { break; }
      if (lvl0) { solved = true; break; }
    } else {
      if (g->confl_rst >= g->rst_lim && g->dec_lvl > 0u) {
        while (g->trail_len > 0u && g->var_lvl[cd_abs(g->trail[g->trail_len - 1u])] > 0u) {
          i32 ll = g->trail[g->trail_len - 1u]; u32 tv = cd_abs(ll);
          g->saved_phase[tv] = (ll > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
          g->vals[tv] = static_cast<i8>(0); g->var_lvl[tv] = 0u; g->var_rsn[tv] = 0u;
          cl_heap_insert(g, tv);
          g->trail_len = g->trail_len - 1u;
        }
        g->qhead = g->trail_len; g->dec_lvl = 0u; g->confl_rst = 0u;
        lrst_cnt = lrst_cnt + 1u;
        u32 lsz = 1u; u32 lsq = 0u; u32 lx = lrst_cnt;
        while (lsz < lx + 1u && lsz < 0x40000000u) { lsz = (lsz << 1u) + 1u; lsq = lsq + 1u; }
        while (lsz - 1u != lx) {
          lsz = (lsz - 1u) >> 1u; lsq = lsq - 1u;
          if (lx >= lsz) { lx = lx - lsz; }
        }
        g->rst_lim = (1u << ((lsq < 20u) ? lsq : 20u)) * 64u;
      }
      u32 pick = cl_heap_pop(g);
      if (pick == 0u) { break; }
      i32 pv = static_cast<i32>(pick);
      i32 dlit = (g->saved_phase[pick] < static_cast<i8>(0)) ? -pv : pv;
      g->dec_lvl = g->dec_lvl + 1u; cl_assign(g, dlit, g->dec_lvl, 0u);
    }
  }
  if (!solved || g->prf_pos == 0ULL) { return 0ULL; }
  return cd_format_lrat_cpcp(st, g, out_cert, out_cap);
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) cdclt_cpcp_out "
#include \"sundance_p1_3_cdclt.hpp\"

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses);
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters);

namespace sundance {

static inline void cd_wr32(u8 * p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16u) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24u);
}
static inline void cd_wr64(u8 * p, u64 off, u64 v) {
  cd_wr32(p, off, static_cast<u32>(v & 0xFFFFFFFFULL));
  cd_wr32(p, off + 4ULL, static_cast<u32>(v >> 32ULL));
}

static u64 cd_serialize_out_prob(const CdclTState * st, u8 * dst, u64 cap) {
  const DagView * d = st->dag;
  u32 ns = d->n_sorts; u32 nsy = st->orig_n_syms; u32 nn = d->n_nodes; u32 np = d->n_pool;
  u32 nl = st->n_prob_lits;
  u32 na = st->orig_n_prob_asserts;
  u32 ndt = st->n_prob_dt;
  u64 p_bytes = (static_cast<u64>(np) * 4ULL + 7ULL) & (~7ULL);
  u64 a_bytes = (static_cast<u64>(na) * 4ULL + 7ULL) & (~7ULL);
  u64 d_bytes = (static_cast<u64>(ndt) * 4ULL + 7ULL) & (~7ULL);
  u64 tot = 64ULL + static_cast<u64>(ns) * 16ULL + static_cast<u64>(nsy) * 16ULL +
            static_cast<u64>(nn) * 16ULL + p_bytes + static_cast<u64>(nl) * 8ULL +
            a_bytes + d_bytes;
  if (tot > cap) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cd_wr32(dst, 0ULL, 0x31435043u); cd_wr32(dst, 4ULL, 1u);
  cd_wr32(dst, 8ULL, ns);  cd_wr32(dst, 12ULL, nsy); cd_wr32(dst, 16ULL, nn);
  cd_wr32(dst, 20ULL, np); cd_wr32(dst, 24ULL, nl);  cd_wr32(dst, 28ULL, na);
  cd_wr32(dst, 36ULL, ndt); cd_wr32(dst, 40ULL, static_cast<u32>(tot));
  u64 cur = 64ULL;
  for (u32 i = 0u; i < ns; i = i + 1u) {
    cd_wr32(dst, cur, d->sorts[i].self); cd_wr32(dst, cur + 4ULL, d->sorts[i].kind);
    cd_wr32(dst, cur + 8ULL, d->sorts[i].a); cd_wr32(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nsy; i = i + 1u) {
    cd_wr32(dst, cur, d->syms[i].self); cd_wr32(dst, cur + 4ULL, d->syms[i].kind_arity);
    cd_wr32(dst, cur + 8ULL, d->syms[i].ret_sort); cd_wr32(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    cd_wr32(dst, cur, d->nodes[i].a0); cd_wr32(dst, cur + 4ULL, d->nodes[i].a1);
    cd_wr32(dst, cur + 8ULL, d->nodes[i].op_ar); cd_wr32(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < np; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, d->pool[i]); }
  cur = cur + p_bytes;
  for (u32 i = 0u; i < nl; i = i + 1u) { cd_wr64(dst, cur + i * 8ULL, st->prob_lits[i]); }
  cur = cur + static_cast<u64>(nl) * 8ULL;
  for (u32 i = 0u; i < na; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, st->prob_asserts[i]); }
  cur = cur + a_bytes;
  for (u32 i = 0u; i < ndt; i = i + 1u) { cd_wr32(dst, cur + i * 4ULL, st->prob_dt[i]); }
  return tot;
}

static u32 cd_model_eid_val(const CdclTState * st, u32 eid, u32 sort_id) {
  const DagView * d = st->dag; const Egraph * eg = st->eg;
  if (eid >= eg->n_terms) { return 0u; }
  if (sort_id == d->bool_sort) {
    u32 r = eg_find(eg, eid); u32 cur = r; u32 guard = 0u;
    while (guard <= eg->n_terms) {
      guard = guard + 1u;
      u32 et = eg->node_term[cur];
      if (et < d->n_nodes) {
        if (node_op(d->nodes[et]) == OP_BOOL_TRUE) { return 1u; }
        if (node_op(d->nodes[et]) == OP_BOOL_FALSE) { return 0u; }
        u32 bv = (et < eg->cap_dag_terms) ? st->term_to_var[et] : 0u;
        if (bv > 0u && st->assignments[bv] != 0) {
          return (st->assignments[bv] > 0) ? 1u : 0u;
        }
        if (et < eg->cap_dag_terms && st->tseitin_done[et] == 2u) {
          i32 tl = st->tseitin_lits[et];
          u32 tv = (tl > 0) ? static_cast<u32>(tl) : static_cast<u32>(-tl);
          if (tv > 0u && tv <= st->n_vars && st->assignments[tv] != 0) {
            return ((st->assignments[tv] > 0) == (tl > 0)) ? 1u : 0u;
          }
        }
      }
      cur = eg->class_next[cur];
      if (cur == r) { break; }
    }
    return 0u;
  }
  return eg_find(eg, eid);
}

static u64 cd_collect_arr_pairs(CdclTState * st, u32 rep, u32 arr_sort) {
  const DagView * d = st->dag; const Egraph * eg = st->eg; const ArrayTheoryEngine * at = st->at;
  u32 def_val = 0u;
  if (at == nullptr || arr_sort >= d->n_sorts) { return 0ULL; }
  u32 idx_sort = d->sorts[arr_sort].a; u32 elem_sort = d->sorts[arr_sort].b;
  u32 max_p = (st->cap_vars >= 16u) ? (st->cap_vars >> 1u) : 8u;
  if (max_p > 2048u) { max_p = 2048u; }
  u32 np = 0u; u32 cur_r = rep; bool has_def = false;
  for (u32 hop = 0u; hop < 64u; hop = hop + 1u) {
    for (u32 ci = 0u; ci < at->n_consts && !has_def; ci = ci + 1u) {
      if (at->consts[ci].arr_sort == arr_sort &&
          eg_are_equal(eg, cur_r, at->consts[ci].const_eid)) {
        def_val = cd_model_eid_val(st, at->consts[ci].val_eid, elem_sort);
        has_def = true;
      }
    }
    for (u32 si = 0u; si < at->n_selects && np < max_p; si = si + 1u) {
      if (at->selects[si].arr_sort != arr_sort ||
          !eg_are_equal(eg, cur_r, at->selects[si].arr_eid)) {
        continue;
      }
      u32 iv = cd_model_eid_val(st, at->selects[si].idx_eid, idx_sort);
      u32 ev = cd_model_eid_val(st, at->selects[si].sel_eid, elem_sort);
      bool seen = false;
      for (u32 k = 0u; k < np; k = k + 1u) { if (st->scratch_tids[k * 2u] == iv) { seen = true; } }
      if (!seen) { st->scratch_tids[np * 2u] = iv; st->scratch_tids[np * 2u + 1u] = ev; np += 1u; }
    }
    u32 next_r = CPC_NONE_ID;
    for (u32 wi = 0u; wi < at->n_stores && np < max_p; wi = wi + 1u) {
      if (at->stores[wi].arr_sort != arr_sort ||
          !eg_are_equal(eg, cur_r, at->stores[wi].store_eid)) {
        continue;
      }
      u32 iv = cd_model_eid_val(st, at->stores[wi].idx_eid, idx_sort);
      u32 ev = cd_model_eid_val(st, at->stores[wi].val_eid, elem_sort);
      bool seen = false;
      for (u32 k = 0u; k < np; k = k + 1u) { if (st->scratch_tids[k * 2u] == iv) { seen = true; } }
      if (!seen) { st->scratch_tids[np * 2u] = iv; st->scratch_tids[np * 2u + 1u] = ev; np += 1u; }
      u32 br = eg_find(eg, at->stores[wi].base_eid);
      if (br != cur_r && next_r == CPC_NONE_ID) { next_r = br; }
    }
    if (next_r == CPC_NONE_ID) { break; }
    cur_r = next_r;
  }
  return (static_cast<u64>(def_val) << 32ULL) | static_cast<u64>(np);
}

static u64 cd_emit_uf_dt_model(CdclTState * st, u8 * dst, u64 cap) {
  if (cap < 32ULL) { return 0ULL; }
  const DagView * d = st->dag; const Egraph * eg = st->eg;
  u32 magic = (st->dq->n_dt_sorts > 0u) ? DTMD_MAGIC_U32 : UFMD_MAGIC_U32;
  u64 pos = 16ULL; u32 n_ent = 0u;
  if (magic == DTMD_MAGIC_U32) {
    u32 n_cls = 0u; u32 fresh_leaf = 1u;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) == e) { n_cls = n_cls + 1u; }
    }
    if (pos + 8ULL + static_cast<u64>(n_cls) * 16ULL > cap) { return 0ULL; }
    cd_wr32(dst, pos, n_cls); cd_wr32(dst, pos + 4ULL, 0u); pos = pos + 8ULL;
    for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
      if (eg_find(eg, e) != e) { continue; }
      u32 csym = CPC_NONE_ID; u32 c_eid = e; u32 t_ci = CPC_NONE_ID; u32 cur = e; u32 g = 0u;
      while (g <= eg->n_terms) {
        g = g + 1u; u32 ci = dt_eid_ctor_idx(st->dq, eg, cur);
        if (ci != CPC_NONE_ID) { csym = st->dq->dt_ctors[ci].ctor_sym; c_eid = cur; break; }
        cur = eg->class_next[cur]; if (cur == e) { break; }
      }
      u32 tid = eg->node_term[e]; u32 sid = (tid < d->n_nodes) ? d->nodes[tid].sort_id : 0u;
      u32 car = (csym != CPC_NONE_ID) ? eg->node_arity[c_eid] : 0u;
      if (csym == CPC_NONE_ID && dt_find_sort_idx(st->dq, sid) != CPC_NONE_ID) {
        for (u32 k = 0u; k < st->dq->n_tester_asns; k = k + 1u) {
          if (st->dq->tester_asns[k].tester_lit > 0 &&
              eg_find(eg, st->dq->tester_asns[k].term_eid) == e) {
            t_ci = st->dq->tester_asns[k].ctor_idx;
            csym = st->dq->dt_ctors[t_ci].ctor_sym;
            car = st->dq->dt_ctors[t_ci].arity;
            break;
          }
        }
        if (csym == CPC_NONE_ID) { return 0ULL; }
      }
      if (pos + 16ULL + static_cast<u64>(car) * 4ULL > cap) { return 0ULL; }
      cd_wr32(dst, pos, e); cd_wr32(dst, pos + 4ULL, sid);
      cd_wr32(dst, pos + 8ULL, csym); cd_wr32(dst, pos + 12ULL, car); pos = pos + 16ULL;
      for (u32 j = 0u; j < car; j = j + 1u) {
        u32 ae = 0u;
        if (t_ci == CPC_NONE_ID) {
          ae = eg_find(eg, eg->arg_pool[eg->node_args_off[c_eid] + j]);
        } else {
          u32 want_sel = st->dq->sel_syms[st->dq->dt_ctors[t_ci].sel_off + j];
          bool found_sel = false;
          for (u32 se = 0u; se < eg->n_terms; se = se + 1u) {
            if (eg->node_sym[se] == want_sel && eg->node_arity[se] == 1u &&
                eg_find(eg, eg->arg_pool[eg->node_args_off[se]]) == e) {
              ae = eg_find(eg, se); found_sel = true; break;
            }
          }
          if (!found_sel) { ae = eg->n_terms + fresh_leaf; fresh_leaf = fresh_leaf + 1u; }
        }
        cd_wr32(dst, pos, ae); pos = pos + 4ULL;
      }
    }
    u64 ap = (pos + 7ULL) & (~7ULL);
    for (u64 z = pos; z < ap && z < cap; z = z + 1ULL) { dst[z] = 0u; }
    pos = ap;
  }
  for (u32 s = 0u; s < st->orig_n_syms; s = s + 1u) {
    SymRec const & sy = d->syms[s];
    u32 sk = sym_kind(sy);
    if (sk != SYM_FUN && sk != SYM_SEL) { continue; }
    u32 ar = sym_arity(sy);
    if (ar == 0u && sk == SYM_FUN) {
      if (sy.ret_sort < d->n_sorts && d->sorts[sy.ret_sort].kind == SORT_ARRAY) {
        u32 rep = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            if (t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
              rep = eg_find(eg, eg->term_to_eid[t]);
            }
            break;
          }
        }
        u64 arr_pk = cd_collect_arr_pairs(st, rep, sy.ret_sort);
        u32 np = static_cast<u32>(arr_pk & 0xFFFFFFFFULL);
        u32 def_val = static_cast<u32>(arr_pk >> 32ULL);
        if (pos + 16ULL + static_cast<u64>(np) * 8ULL > cap) { return 0ULL; }
        cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 3u);
        cd_wr32(dst, pos + 8ULL, np); cd_wr32(dst, pos + 12ULL, def_val);
        pos = pos + 16ULL;
        for (u32 k = 0u; k < np; k = k + 1u) {
          cd_wr32(dst, pos, st->scratch_tids[k * 2u]);
          cd_wr32(dst, pos + 4ULL, st->scratch_tids[k * 2u + 1u]);
          pos = pos + 8ULL;
        }
        n_ent = n_ent + 1u;
        continue;
      }
      if (pos + 16ULL > cap) { return 0ULL; }
      if (sy.ret_sort == d->bool_sort) {
        u32 bval = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            u32 v = (t < eg->cap_dag_terms) ? st->term_to_var[t] : 0u;
            if (v > 0u && st->assignments[v] > 0) { bval = 1u; }
            break;
          }
        }
        cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 0u);
        cd_wr32(dst, pos + 8ULL, bval); cd_wr32(dst, pos + 12ULL, 0u);
      } else {
        u32 rep = 0u;
        for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
          if (node_op(d->nodes[t]) == OP_SYM_REF && d->nodes[t].a0 == s) {
            if (t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
              rep = eg_find(eg, eg->term_to_eid[t]);
            }
            break;
          }
        }
        cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 1u);
        cd_wr32(dst, pos + 8ULL, rep); cd_wr32(dst, pos + 12ULL, sy.ret_sort);
      }
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    } else if (ar > 0u) {
      u32 nrows = 0u;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] == s && eg->node_arity[e] == ar) { nrows = nrows + 1u; }
      }
      if (sk == SYM_SEL && nrows == 0u) { continue; }
      u64 rbytes = static_cast<u64>(nrows) * static_cast<u64>(ar + 1u) * 4ULL;
      u64 abytes = (rbytes + 7ULL) & (~7ULL);
      if (pos + 16ULL + abytes > cap) { return 0ULL; }
      cd_wr32(dst, pos, s); cd_wr32(dst, pos + 4ULL, 2u);
      cd_wr32(dst, pos + 8ULL, ar | (nrows << 16u)); cd_wr32(dst, pos + 12ULL, sy.ret_sort);
      pos = pos + 16ULL; u64 rstart = pos;
      for (u32 e = 0u; e < eg->n_terms; e = e + 1u) {
        if (eg->node_sym[e] != s || eg->node_arity[e] != ar) { continue; }
        for (u32 j = 0u; j < ar; j = j + 1u) {
          u32 ae = eg->arg_pool[eg->node_args_off[e] + j];
          u32 asid = (sy.pool_off + j < d->n_pool) ? d->pool[sy.pool_off + j] : 0xFFFFFFFFu;
          cd_wr32(dst, pos, cd_model_eid_val(st, ae, asid)); pos = pos + 4ULL;
        }
        cd_wr32(dst, pos, cd_model_eid_val(st, e, sy.ret_sort)); pos = pos + 4ULL;
      }
      for (u64 z = pos; z < rstart + abytes; z = z + 1ULL) { dst[z] = 0u; }
      pos = rstart + abytes; n_ent = n_ent + 1u;
    }
  }
  for (u32 t = 0u; t < st->orig_n_nodes; t = t + 1u) {
    u32 op = node_op(d->nodes[t]);
    if ((op == OP_INT_POS || op == OP_INT_NEG || (op >= 0x0020u && op <= 0x0024u)) &&
        t < eg->cap_dag_terms && eg->term_to_eid[t] != CPC_NONE_ID) {
      if (pos + 16ULL > cap) { return 0ULL; }
      cd_wr32(dst, pos, t); cd_wr32(dst, pos + 4ULL, 4u);
      cd_wr32(dst, pos + 8ULL, eg_find(eg, eg->term_to_eid[t]));
      cd_wr32(dst, pos + 12ULL, d->nodes[t].sort_id);
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    }
  }
  u64 tot = (pos + 7ULL) & (~7ULL);
  if (tot > cap) { return 0ULL; }
  for (u64 z = pos; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  cd_wr32(dst, 0ULL, magic); cd_wr32(dst, 4ULL, 1u);
  cd_wr32(dst, 8ULL, n_ent); cd_wr32(dst, 12ULL, static_cast<u32>(tot));
  return tot;
}

static u64 cd_solve_prob_annot_core(const u8 * prob_ptr, u64 prob_len_and_it,
                                    const u8 * annot_ptr, u64 annot_len,
                                    u8 * out_ptr, u64 out_and_work_h) {
  if (prob_ptr == nullptr || out_ptr == nullptr || out_and_work_h == 0ULL) { return SOLVE_UNKNOWN; }
  u64 prob_len = prob_len_and_it & 0xFFFFFFFFULL;
  u32 max_it = static_cast<u32>(prob_len_and_it >> 32ULL);
  u64 * wh = reinterpret_cast<u64 *>(out_and_work_h);
  u64 out_cap = wh[0]; u8 * work_ptr = reinterpret_cast<u8 *>(wh[1]); u64 work_cap = wh[2];
  if (out_cap < 128ULL || work_ptr == nullptr || work_cap < 262144ULL) { return SOLVE_UNKNOWN; }
  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { out_ptr[i] = 0u; }
  u32 nn_est = 128u; u32 eg_est = 128u; bool has_th = false;
  if (prob_len >= 64ULL) {
    u32 ns_p = static_cast<u32>(prob_ptr[8]) | (static_cast<u32>(prob_ptr[9]) << 8u);
    u32 nsy_est = static_cast<u32>(prob_ptr[12]) | (static_cast<u32>(prob_ptr[13]) << 8u) |
                  (static_cast<u32>(prob_ptr[14]) << 16u);
    nn_est = static_cast<u32>(prob_ptr[16]) | (static_cast<u32>(prob_ptr[17]) << 8u) |
             (static_cast<u32>(prob_ptr[18]) << 16u);
    u32 ndt_p = static_cast<u32>(prob_ptr[36]) | (static_cast<u32>(prob_ptr[37]) << 8u);
    if (ndt_p > 0u) { has_th = true; }
    u64 so = 64ULL;
    u64 no = so + static_cast<u64>(ns_p + nsy_est) * 16ULL;
    if (no + static_cast<u64>(nn_est) * 16ULL <= prob_len) {
      u32 bsid = 0u; bool saw_b = false;
      for (u32 s = 0u; s < ns_p; s = s + 1u) {
        u8 sk = prob_ptr[so + static_cast<u64>(s) * 16ULL + 4ULL];
        if (sk == 0u && !saw_b) { bsid = s; saw_b = true; }
        if (sk == static_cast<u8>(SORT_ARRAY)) { has_th = true; }
      }
      u32 cnt = 16u;
      for (u32 i = 0u; i < nn_est; i = i + 1u) {
        u64 r = no + static_cast<u64>(i) * 16ULL;
        u32 op = static_cast<u32>(prob_ptr[r + 8ULL]) |
                 (static_cast<u32>(prob_ptr[r + 9ULL]) << 8u);
        u32 sid = static_cast<u32>(prob_ptr[r + 12ULL]) |
                  (static_cast<u32>(prob_ptr[r + 13ULL]) << 8u);
        if (sid != bsid || op == OP_SYM_APP) { cnt = cnt + 1u; }
        if (op == OP_FORALL || op == OP_EXISTS) { has_th = true; }
      }
      eg_est = cnt;
    } else {
      eg_est = nn_est;
    }
  }
  u32 min_t = eg_est + 64u;
  u32 pad_t = (!has_th && work_cap >= 16777216ULL) ? 2048u : 256u;
  u32 want_t = eg_est + (eg_est >> 2u) + pad_t;
  if (want_t < min_t) { want_t = min_t; }
  u32 max_by_mem = static_cast<u32>(work_cap / (has_th ? 4608ULL : 2560ULL));
  if (want_t > max_by_mem) { want_t = (min_t < max_by_mem) ? max_by_mem : min_t; }
  u32 cap_t = (want_t < 256u) ? 256u : want_t;
  u32 v_ceil = (work_cap >= 200000000ULL) ? 262144u
                 : ((work_cap >= 134217728ULL) ? 204800u : 65536u);
  u32 base_v = (nn_est * 4u + 1024u > cap_t * 2u) ? (nn_est * 4u + 1024u) : (cap_t * 2u);
  if (base_v > v_ceil) { base_v = v_ceil; }
  u64 st_h = 0ULL;
  u64 max_used = has_th ? (work_cap / 2ULL) : ((work_cap * 3ULL) / 4ULL);
  for (u32 att = 0u; att < 8u && st_h == 0ULL; att = att + 1u) {
    u32 cap_v = (att == 0u) ? base_v : ((base_v >> att) < 512u ? 512u : (base_v >> att));
    u32 cap_c = cap_v * 2u;
    u64 try_h = sundance_cdclt_init(work_ptr, work_cap, cap_t, cap_v, cap_c);
    if (try_h != 0ULL) {
      CdclTState * tst = reinterpret_cast<CdclTState *>(try_h);
      if (tst->arena.used <= max_used || cap_t <= 256u) {
        st_h = try_h; break;
      }
    }
    if (att >= 2u && cap_t > min_t) {
      u32 half_t = cap_t >> 1u;
      cap_t = (half_t < min_t) ? min_t : half_t;
    }
  }
  if (st_h == 0ULL) { return SOLVE_UNKNOWN; }
  CdclTState * st = reinterpret_cast<CdclTState *>(st_h);
  if (!cdclt_load_prob_bytes(st, prob_ptr, prob_len, annot_ptr, annot_len)) {
    return SOLVE_UNKNOWN;
  }
  u64 v = sundance_cdclt_solve(st_h, max_it);
  if (v != SOLVE_SAT && v != SOLVE_UNSAT) { return SOLVE_UNKNOWN; }
  u64 plen = cd_serialize_out_prob(st, out_ptr + 32ULL, out_cap - 32ULL);
  if (plen == 0ULL) { return SOLVE_UNKNOWN; }
  u64 pay_off = (32ULL + plen + 7ULL) & (~7ULL);
  if (pay_off >= out_cap) { return SOLVE_UNKNOWN; }
  for (u64 z = 32ULL + plen; z < pay_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  u64 pay_len = (v == SOLVE_SAT)
                  ? cd_emit_uf_dt_model(st, out_ptr + pay_off, out_cap - pay_off)
                  : cd_emit_unsat_cpcp(st, out_ptr + pay_off, out_cap - pay_off);
  if (pay_len == 0ULL) { return SOLVE_UNKNOWN; }
  cd_wr32(out_ptr, 0ULL,  SCPR_MAGIC_U32);
  cd_wr32(out_ptr, 4ULL,  static_cast<u32>(v));
  cd_wr32(out_ptr, 8ULL,  32u);
  cd_wr32(out_ptr, 12ULL, static_cast<u32>(plen));
  cd_wr32(out_ptr, 16ULL, static_cast<u32>(pay_off));
  cd_wr32(out_ptr, 20ULL, static_cast<u32>(pay_len));
  cd_wr32(out_ptr, 24ULL, (v == SOLVE_UNSAT) ? st->n_steps : 0u);
  cd_wr32(out_ptr, 28ULL, (v == SOLVE_UNSAT) ? 1u : 0u);
  return v;
}

extern \"C\" u64 sundance_cdclt_solve_prob_bytes(const u8 * prob_ptr, u64 prob_len_and_it,
                                                 u8 * out_ptr, u64 out_cap,
                                                 u8 * work_ptr, u64 work_cap) {
  if (work_ptr == nullptr || work_cap < 262144ULL + 32ULL) { return SOLVE_UNKNOWN; }
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & (~7ULL);
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 * hdr3 = reinterpret_cast<u64 *>(waddr);
  hdr3[0] = out_cap; hdr3[1] = waddr + 32ULL; hdr3[2] = work_cap - pad - 32ULL;
  return cd_solve_prob_annot_core(prob_ptr, prob_len_and_it, nullptr, 0ULL, out_ptr, waddr);
}

extern \"C\" u64 sundance_cdclt_solve_fe_bytes(const u8 * fe_ptr, u64 fe_len_and_it,
                                               u8 * out_ptr, u64 out_cap,
                                               u8 * work_ptr, u64 work_cap) {
  u64 fe_len = fe_len_and_it & 0xFFFFFFFFULL;
  u64 it_hi = fe_len_and_it & 0xFFFFFFFF00000000ULL;
  if (fe_ptr == nullptr || fe_len < 104ULL || work_ptr == nullptr ||
      work_cap < 262144ULL + 32ULL) { return SOLVE_UNKNOWN; }
  u32 ok = static_cast<u32>(fe_ptr[0]) | (static_cast<u32>(fe_ptr[1]) << 8u);
  u32 poff = static_cast<u32>(fe_ptr[48]) | (static_cast<u32>(fe_ptr[49]) << 8u) |
             (static_cast<u32>(fe_ptr[50]) << 16u) | (static_cast<u32>(fe_ptr[51]) << 24u);
  u32 plen = static_cast<u32>(fe_ptr[52]) | (static_cast<u32>(fe_ptr[53]) << 8u) |
             (static_cast<u32>(fe_ptr[54]) << 16u) | (static_cast<u32>(fe_ptr[55]) << 24u);
  u32 aoff = static_cast<u32>(fe_ptr[100]) | (static_cast<u32>(fe_ptr[101]) << 8u) |
             (static_cast<u32>(fe_ptr[102]) << 16u) | (static_cast<u32>(fe_ptr[103]) << 24u);
  if (ok != 1u || static_cast<u64>(poff) + static_cast<u64>(plen) > fe_len) {
    return SOLVE_UNKNOWN;
  }
  const u8 * aptr = (aoff > 0u && static_cast<u64>(aoff) < fe_len) ? (fe_ptr + aoff) : nullptr;
  u64 alen = (aptr != nullptr) ? (fe_len - static_cast<u64>(aoff)) : 0ULL;
  u64 waddr = (reinterpret_cast<u64>(work_ptr) + 7ULL) & (~7ULL);
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 * hdr3 = reinterpret_cast<u64 *>(waddr);
  hdr3[0] = out_cap; hdr3[1] = waddr + 32ULL; hdr3[2] = work_cap - pad - 32ULL;
  return cd_solve_prob_annot_core(fe_ptr + poff, static_cast<u64>(plen) | it_hi,
                                  aptr, alen, out_ptr, waddr);
}

} // namespace sundance
"

def cdclt_solver_fns : List Fn :=
  cdclt_solver_a_fns ++ cdclt_solver_b_fns

theorem cdclt_solver_fns_wf : ∀ f ∈ cdclt_solver_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact cdclt_solver_a_fns_wf f h
  · exact cdclt_solver_b_fns_wf f h

/-- Functions elaborated in `Sundance.Src.CdclT`. -/
def cdclt_fns : List Fn :=
  cdclt_base_fns ++ cdclt_cpcp_tseitin_fns ++ cdclt_cpcp_theory_fns ++ cdclt_coord_fns ++
  cdclt_solver_fns ++ cdclt_prob_load_fns ++ cdclt_cpcp_lrat_fns ++ cdclt_cpcp_out_fns

/-- Complete topological function list across all 6 `P1-3` `C0++` modules. -/
def cdclTFullFns : List Fn :=
  egraph_fns ++ proof_forest_fns ++ ematch_fns ++ dt_quant_fns ++ array_theory_fns ++ cdclt_fns

/-- Closed acyclic `LeanQbe.T.Module` linking all 6 `P1-3` `C0++` modules (`0` externs). -/
def cdclTFullModule : LeanQbe.T.Module :=
  { fns := cdclTFullFns, externs := [], exits := [] }

end

#guard cdclTFullModule.checkAcyclic == true
#guard cdclTFullModule.externs.isEmpty
#guard cdclTFullModule.exits.isEmpty
#guard (cdclTFullFns.map Fn.name).eraseDups.length == cdclTFullFns.length
#guard cdclt_fns.all (fun f => f.as.length <= 6)

public section

theorem cdclt_fns_wf : ∀ f ∈ cdclt_fns, f.Wf := fun f hf => by
  simp only [cdclt_fns, List.mem_append] at hf
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact cdclt_base_fns_wf f h
  · exact cdclt_cpcp_tseitin_fns_wf f h
  · exact cdclt_cpcp_theory_fns_wf f h
  · exact cdclt_coord_fns_wf f h
  · exact cdclt_solver_fns_wf f h
  · exact cdclt_prob_load_fns_wf f h
  · exact cdclt_cpcp_lrat_fns_wf f h
  · exact cdclt_cpcp_out_fns_wf f h

theorem cdclTFull_fns_wf : ∀ f ∈ cdclTFullFns, f.Wf := fun f hf => by
  simp only [cdclTFullFns, List.mem_append] at hf
  rcases hf with ((((h | h) | h) | h) | h) | h
  · exact egraph_fns_wf f h
  · exact proof_forest_fns_wf f h
  · exact ematch_fns_wf f h
  · exact dt_quant_fns_wf f h
  · exact array_theory_fns_wf f h
  · exact cdclt_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
