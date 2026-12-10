/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Egraph
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph

/-!
# `Sundance.Src.ProofForest`: Iterative LCA Proof Forest & Compact `CC01` Witness Emitter (`P1-3`)

Data-pure `C0++` backtrackable congruence-closure proof forest and `CC01` (`0x31304343`) sub-problem
serializer for `StepOp.subCc` (`0x0082`), checked directly by verified `GrindCheckers.CC.Program`:
- Flat 16B `ProofEdge { target, eq_lit, reason_kind, extra }` array + LIFO `PfUndoEntry` trail.
- Iterative path re-rooting (`pf_reroot_at`) and explicit-stack LCA (`pf_explain_lca`) with $O(N)$
  directed-edge deduplication across diamond congruence graphs (`0` recursion!).
- Iterative post-order `CC01` serializer (`pf_emit_cc01`) collapsing untouched opaque subterms to
  `ATOM`s and supporting both left-associated curried `APP1`/`APP2` chains and `cpcp_hi_lits`
  higher-arity congruence decomposition for `CheckCoreExt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_pf.hpp" "
#ifndef SUNDANCE_P1_3_PF_HPP
#define SUNDANCE_P1_3_PF_HPP

#include \"sundance_p1_3_egraph.hpp\"

namespace sundance {

struct ProofEdge {
  u32 target;
  u32 eq_lit;
  u32 reason_kind;
  u32 extra;
};

struct PfUndoEntry {
  u32 node;
  u32 target;
  u32 eq_lit;
  u32 reason_kind;
  u32 extra;
};

_Static_assert(sizeof(ProofEdge) == 16, \"ProofEdge must be 16B\");
_Static_assert(sizeof(PfUndoEntry) == 20, \"PfUndoEntry must be 20B\");

struct ProofForest {
  ProofEdge * edges;
  PfUndoEntry * undo;
  u32 * level_marks;
  u32 * level_synced;
  u32 * lca_mark;
  u32 * edge_seen;
  u32 * need_node;
  u32 * need_cong;
  u32 * lca_stack;
  u32 * dfs_stack;
  u32 * cc_state;
  u32 * cc_idx;
  u32 * cc_node_buf;
  u32 * out_eq_lhs;
  u32 * out_eq_rhs;
  i32 * out_eq_lit;

  u32 cap_terms;
  u32 undo_len;
  u32 cap_undo;
  u32 decision_level;
  u32 max_levels;
  u32 synced_merges;
  u32 cur_stamp;
  u32 explain_id;
  u32 n_out_eqs;
  u32 cap_out_eqs;
  u32 n_cc_nodes;
  u32 cap_cc_nodes;
  u32 cap_lca;

  u64 stat_explanations;
  u64 stat_cc01_emitted;

  const i32 * cpcp_hi_lits;
  u32 n_cpcp_hi_lits;
  u32 cpcp_hi_failed;
};

bool pf_init(ProofForest * pf, ArenaBump * ab, u32 cap_terms, u32 max_levels);
void pf_sync_from_egraph(ProofForest * pf, const Egraph * eg);
bool pf_push_level(ProofForest * pf, const Egraph * eg);
void pf_backtrack(ProofForest * pf, u32 target_lvl);
bool pf_assert_equal(ProofForest * pf, Egraph * eg, u32 u, u32 v, i32 eq_lit);
bool pf_assert_disequal(ProofForest * pf, Egraph * eg, u32 u, u32 v, i32 diseq_lit);
bool pf_explain_lca(ProofForest * pf, const Egraph * eg, u32 a, u32 b);
u32 pf_emit_cc01(ProofForest * pf, const Egraph * eg, bool mode_diseq,
                 u32 lhs_eid, u32 rhs_eid, u32 * out_words, u32 out_cap_words);
u32 pf_extract_conflict_clause(const ProofForest * pf, i32 diseq_lit,
                               i32 * out_lits, u32 max_lits);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) proof_forest_a "
#include \"sundance_p1_3_pf.hpp\"

namespace sundance {

static inline void pf_save_edge(ProofForest * pf, u32 node) {
  if (pf->decision_level > 0u && pf->undo_len < pf->cap_undo) {
    u32 pos = pf->undo_len;
    ProofEdge const & cur = pf->edges[node];
    pf->undo[pos].node = node;
    pf->undo[pos].target = cur.target;
    pf->undo[pos].eq_lit = cur.eq_lit;
    pf->undo[pos].reason_kind = cur.reason_kind;
    pf->undo[pos].extra = cur.extra;
    pf->undo_len = pos + 1u;
  }
}

bool pf_init(ProofForest * pf, ArenaBump * ab, u32 cap_terms, u32 max_levels) {
  if (cap_terms < 8u) { cap_terms = 8u; }
  if (max_levels < 8u) { max_levels = 8u; }
  u32 cap_undo = cap_terms * 16u;
  u32 cap_lca = cap_terms * 4u;
  u32 cap_cc = cap_terms * 4u;

  pf->edges = reinterpret_cast<ProofEdge *>(
      ab->alloc_bytes(static_cast<u64>(cap_terms) * sizeof(ProofEdge), 8ULL));
  pf->undo = reinterpret_cast<PfUndoEntry *>(
      ab->alloc_bytes(static_cast<u64>(cap_undo) * sizeof(PfUndoEntry), 8ULL));
  pf->level_marks = reinterpret_cast<u32 *>(ab->alloc_bytes((max_levels + 1u) * 4ULL, 4ULL));
  pf->level_synced = reinterpret_cast<u32 *>(ab->alloc_bytes((max_levels + 1u) * 4ULL, 4ULL));
  pf->lca_mark = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->edge_seen = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->need_node = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->need_cong = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->lca_stack = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_lca * 8ULL, 4ULL));
  pf->dfs_stack = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 8ULL, 4ULL));
  pf->cc_state = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->cc_idx = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->cc_node_buf = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_cc * 16ULL, 4ULL));
  pf->out_eq_lhs = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->out_eq_rhs = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));
  pf->out_eq_lit = reinterpret_cast<i32 *>(ab->alloc_bytes(cap_terms * 4ULL, 4ULL));

  if (pf->edges == nullptr || pf->undo == nullptr || pf->level_marks == nullptr ||
      pf->level_synced == nullptr || pf->lca_mark == nullptr || pf->edge_seen == nullptr ||
      pf->need_node == nullptr || pf->need_cong == nullptr || pf->lca_stack == nullptr ||
      pf->dfs_stack == nullptr || pf->cc_state == nullptr || pf->cc_idx == nullptr ||
      pf->cc_node_buf == nullptr || pf->out_eq_lhs == nullptr || pf->out_eq_rhs == nullptr ||
      pf->out_eq_lit == nullptr) {
    return false;
  }

  for (u32 i = 0u; i < cap_terms; i = i + 1u) {
    pf->edges[i].target = CPC_NONE_ID;
    pf->edges[i].eq_lit = 0u;
    pf->edges[i].reason_kind = PF_REASON_ROOT;
    pf->edges[i].extra = 0u;
  }

  pf->cap_terms = cap_terms;
  pf->undo_len = 0u;
  pf->cap_undo = cap_undo;
  pf->decision_level = 0u;
  pf->max_levels = max_levels;
  pf->synced_merges = 0u;
  pf->cur_stamp = 1u;
  pf->explain_id = 1u;
  pf->n_out_eqs = 0u;
  pf->cap_out_eqs = cap_terms;
  pf->n_cc_nodes = 0u;
  pf->cap_cc_nodes = cap_cc;
  pf->cap_lca = cap_lca;
  pf->stat_explanations = 0ULL;
  pf->stat_cc01_emitted = 0ULL;
  pf->cpcp_hi_lits = nullptr;
  pf->n_cpcp_hi_lits = 0u;
  pf->cpcp_hi_failed = 0u;
  return true;
}

static inline u64 pf_root_and_depth_packed(const ProofForest * pf, u32 u) {
  u32 cur = u;
  u32 d = 0u;
  while (d <= pf->cap_terms) {
    u32 nxt = pf->edges[cur].target;
    if (nxt == CPC_NONE_ID || nxt >= pf->cap_terms) {
      return (static_cast<u64>(d) << 32ULL) | static_cast<u64>(cur);
    }
    cur = nxt;
    d = d + 1u;
  }
  return (static_cast<u64>(d) << 32ULL) | static_cast<u64>(cur);
}

static inline void pf_reroot_at(ProofForest * pf, u32 u) {
  u32 cur = u;
  u32 prev_target = CPC_NONE_ID;
  u32 prev_lit = 0u;
  u32 prev_kind = PF_REASON_ROOT;
  u32 prev_extra = 0u;
  u32 steps = 0u;
  while (cur != CPC_NONE_ID && cur < pf->cap_terms && steps <= pf->cap_terms) {
    u32 old_target = pf->edges[cur].target;
    u32 old_lit = pf->edges[cur].eq_lit;
    u32 old_kind = pf->edges[cur].reason_kind;
    u32 old_extra = pf->edges[cur].extra;
    pf_save_edge(pf, cur);
    pf->edges[cur].target = prev_target;
    pf->edges[cur].eq_lit = prev_lit;
    pf->edges[cur].reason_kind = prev_kind;
    pf->edges[cur].extra = prev_extra;
    if (old_target == CPC_NONE_ID) {
      break;
    }
    prev_target = cur;
    prev_lit = old_lit;
    prev_kind = old_kind;
    prev_extra = old_extra;
    cur = old_target;
    steps = steps + 1u;
  }
}

static inline void pf_add_edge(ProofForest * pf, u32 u, u32 v, i32 eq_lit, u32 reason_kind) {
  if (u >= pf->cap_terms || v >= pf->cap_terms || u == v) { return; }
  u64 pu = pf_root_and_depth_packed(pf, u);
  u64 pv = pf_root_and_depth_packed(pf, v);
  u32 ru = static_cast<u32>(pu & 0xFFFFFFFFULL);
  u32 rv = static_cast<u32>(pv & 0xFFFFFFFFULL);
  if (ru == rv) { return; }
  u32 du = static_cast<u32>(pu >> 32ULL);
  u32 dv = static_cast<u32>(pv >> 32ULL);
  if (du > dv) {
    u32 tmp = u; u = v; v = tmp;
  }
  pf_reroot_at(pf, u);
  pf_save_edge(pf, u);
  pf->edges[u].target = v;
  pf->edges[u].eq_lit = static_cast<u32>(eq_lit);
  pf->edges[u].reason_kind = reason_kind;
  pf->edges[u].extra = pf->synced_merges;
}

void pf_sync_from_egraph(ProofForest * pf, const Egraph * eg) {
  if (eg->n_merge_log < pf->synced_merges) {
    pf->synced_merges = eg->n_merge_log;
  }
  while (pf->synced_merges < eg->n_merge_log) {
    u32 idx = pf->synced_merges;
    MergeLogEntry const & m = eg->merge_log[idx];
    pf_add_edge(pf, m.lhs, m.rhs, m.lit, m.reason_kind);
    pf->synced_merges = idx + 1u;
  }
}

bool pf_push_level(ProofForest * pf, const Egraph * eg) {
  pf_sync_from_egraph(pf, eg);
  if (pf->decision_level >= pf->max_levels) { return false; }
  pf->level_marks[pf->decision_level] = pf->undo_len;
  pf->level_synced[pf->decision_level] = pf->synced_merges;
  pf->decision_level = pf->decision_level + 1u;
  return true;
}

void pf_backtrack(ProofForest * pf, u32 target_lvl) {
  if (target_lvl >= pf->decision_level) { return; }
  u32 mark = pf->level_marks[target_lvl];
  while (pf->undo_len > mark) {
    pf->undo_len = pf->undo_len - 1u;
    PfUndoEntry const & u = pf->undo[pf->undo_len];
    pf->edges[u.node].target = u.target;
    pf->edges[u.node].eq_lit = u.eq_lit;
    pf->edges[u.node].reason_kind = u.reason_kind;
    pf->edges[u.node].extra = u.extra;
  }
  pf->synced_merges = pf->level_synced[target_lvl];
  pf->decision_level = target_lvl;
}

bool pf_assert_equal(ProofForest * pf, Egraph * eg, u32 u, u32 v, i32 eq_lit) {
  bool ok = eg_assert_equal(eg, u, v, eq_lit);
  pf_sync_from_egraph(pf, eg);
  return ok;
}

bool pf_assert_disequal(ProofForest * pf, Egraph * eg, u32 u, u32 v, i32 diseq_lit) {
  bool ok = eg_assert_disequal(eg, u, v, diseq_lit);
  pf_sync_from_egraph(pf, eg);
  return ok;
}

} // namespace sundance
"

cpp0_decl! (wf := true, prune_inline := true) proof_forest_b "
#include \"sundance_p1_3_pf.hpp\"

namespace sundance {

static inline u32 pf_walk_branch_to_lca(ProofForest * pf, const Egraph * eg,
                                        u32 start, u32 lca, u32 lca_top) {
  u32 cur = start;
  u32 steps = 0u;
  u32 eid_stamp = pf->explain_id;
  while (cur != lca && cur < pf->cap_terms && steps <= pf->cap_terms) {
    u32 par = pf->edges[cur].target;
    u32 rkind = pf->edges[cur].reason_kind;
    i32 rlit = static_cast<i32>(pf->edges[cur].eq_lit);
    if (par == CPC_NONE_ID || par >= pf->cap_terms) { break; }
    if (pf->edge_seen[cur] != eid_stamp) {
      pf->edge_seen[cur] = eid_stamp;
      pf->need_node[cur] = eid_stamp;
      pf->need_node[par] = eid_stamp;
      if (rkind == PF_REASON_EQ) {
        if (pf->n_out_eqs < pf->cap_out_eqs) {
          u32 k = pf->n_out_eqs;
          pf->out_eq_lhs[k] = cur;
          pf->out_eq_rhs[k] = par;
          pf->out_eq_lit[k] = rlit;
          pf->n_out_eqs = k + 1u;
        } else {
          pf->cpcp_hi_failed = 1u;
        }
      } else if (rkind == PF_REASON_CONG) {
        u32 ar = eg->node_arity[cur];
        u32 midx = pf->edges[cur].extra;
        if (ar > 2u && pf->cpcp_hi_lits != nullptr) {
          i32 hlit = (midx < pf->n_cpcp_hi_lits) ? pf->cpcp_hi_lits[midx] : 0;
          if (hlit == 0 || pf->n_out_eqs >= pf->cap_out_eqs) {
            pf->cpcp_hi_failed = 1u;
          } else {
            u32 k = pf->n_out_eqs;
            pf->out_eq_lhs[k] = cur;
            pf->out_eq_rhs[k] = par;
            pf->out_eq_lit[k] = hlit;
            pf->n_out_eqs = k + 1u;
          }
        } else {
          pf->need_cong[cur] = eid_stamp;
          pf->need_cong[par] = eid_stamp;
          u32 off_c = eg->node_args_off[cur];
          u32 off_p = eg->node_args_off[par];
          for (u32 j = 0u; j < ar; j = j + 1u) {
            u32 ac = eg->arg_pool[off_c + j];
            u32 ap = eg->arg_pool[off_p + j];
            pf->need_node[ac] = eid_stamp;
            pf->need_node[ap] = eid_stamp;
            if (ac != ap) {
              if (lca_top < pf->cap_lca) {
                pf->lca_stack[lca_top * 2u] = ac;
                pf->lca_stack[lca_top * 2u + 1u] = ap;
                lca_top = lca_top + 1u;
              } else {
                pf->cpcp_hi_failed = 1u;
              }
            }
          }
        }
      }
    }
    cur = par;
    steps = steps + 1u;
  }
  return lca_top;
}

bool pf_explain_lca(ProofForest * pf, const Egraph * eg, u32 a, u32 b) {
  pf_sync_from_egraph(pf, eg);
  if (a >= eg->n_terms || b >= eg->n_terms) { return false; }
  pf->explain_id = pf->explain_id + 1u;
  if (pf->explain_id == 0u) {
    for (u32 i = 0u; i < pf->cap_terms; i = i + 1u) {
      pf->edge_seen[i] = 0u;
      pf->need_node[i] = 0u;
      pf->need_cong[i] = 0u;
    }
    pf->explain_id = 1u;
  }
  u32 eid_stamp = pf->explain_id;
  pf->n_out_eqs = 0u;
  pf->cpcp_hi_failed = 0u;
  pf->need_node[a] = eid_stamp;
  pf->need_node[b] = eid_stamp;
  pf->stat_explanations = pf->stat_explanations + 1ULL;

  if (a == b) { return true; }
  pf->lca_stack[0u] = a;
  pf->lca_stack[1u] = b;
  u32 lca_top = 1u;
  u32 iter_guard = 0u;
  u32 max_iters = pf->cap_terms * 4u + 16u;

  while (lca_top > 0u && iter_guard < max_iters) {
    iter_guard = iter_guard + 1u;
    lca_top = lca_top - 1u;
    u32 x = pf->lca_stack[lca_top * 2u];
    u32 y = pf->lca_stack[lca_top * 2u + 1u];
    if (x == y) { continue; }

    pf->cur_stamp = pf->cur_stamp + 1u;
    if (pf->cur_stamp == 0u) {
      for (u32 i = 0u; i < pf->cap_terms; i = i + 1u) { pf->lca_mark[i] = 0u; }
      pf->cur_stamp = 1u;
    }
    u32 pstamp = pf->cur_stamp;

    u32 cx = x;
    u32 s1 = 0u;
    while (cx != CPC_NONE_ID && cx < pf->cap_terms && s1 <= pf->cap_terms) {
      pf->lca_mark[cx] = pstamp;
      cx = pf->edges[cx].target;
      s1 = s1 + 1u;
    }

    u32 cy = y;
    u32 s2 = 0u;
    while (cy != CPC_NONE_ID && cy < pf->cap_terms &&
           pf->lca_mark[cy] != pstamp && s2 <= pf->cap_terms) {
      cy = pf->edges[cy].target;
      s2 = s2 + 1u;
    }
    if (cy == CPC_NONE_ID || cy >= pf->cap_terms || pf->lca_mark[cy] != pstamp) {
      return false;
    }

    lca_top = pf_walk_branch_to_lca(pf, eg, x, cy, lca_top);
    lca_top = pf_walk_branch_to_lca(pf, eg, y, cy, lca_top);
  }
  return lca_top == 0u && pf->cpcp_hi_failed == 0u;
}

static inline u32 pf_push_cc_node(ProofForest * pf, u32 tag, u32 sym, u32 a0, u32 a1) {
  if (pf->n_cc_nodes >= pf->cap_cc_nodes) { return CPC_NONE_ID; }
  u32 idx = pf->n_cc_nodes;
  u32 base = idx * 4u;
  pf->cc_node_buf[base] = tag;
  pf->cc_node_buf[base + 1u] = sym;
  pf->cc_node_buf[base + 2u] = a0;
  pf->cc_node_buf[base + 3u] = a1;
  pf->n_cc_nodes = idx + 1u;
  return idx;
}

u32 pf_emit_cc01(ProofForest * pf, const Egraph * eg, bool mode_diseq,
                 u32 lhs_eid, u32 rhs_eid, u32 * out_words, u32 out_cap_words) {
  if (!pf_explain_lca(pf, eg, lhs_eid, rhs_eid)) { return 0u; }
  u32 eid_stamp = pf->explain_id;
  pf->n_cc_nodes = 0u;
  for (u32 i = 0u; i < eg->n_terms; i = i + 1u) {
    pf->cc_state[i] = 0u;
    pf->cc_idx[i] = CPC_NONE_ID;
  }

  for (u32 root = 0u; root < eg->n_terms; root = root + 1u) {
    if (pf->need_node[root] != eid_stamp || pf->cc_state[root] != 0u) {
      continue;
    }
    pf->dfs_stack[0u] = root;
    pf->dfs_stack[1u] = 0u;
    u32 sp = 1u;
    while (sp > 0u) {
      u32 u = pf->dfs_stack[(sp - 1u) * 2u];
      u32 cur_c = pf->dfs_stack[(sp - 1u) * 2u + 1u];
      if (pf->cc_state[u] == 2u) {
        sp = sp - 1u;
        continue;
      }
      u32 ar = eg->node_arity[u];
      if (pf->need_cong[u] != eid_stamp || ar == 0u) {
        u32 idx = pf_push_cc_node(pf, 0u, u, 0u, 0u);
        if (idx == CPC_NONE_ID) { return 0u; }
        pf->cc_idx[u] = idx;
        pf->cc_state[u] = 2u;
        sp = sp - 1u;
      } else {
        pf->cc_state[u] = 1u;
        u32 aoff = eg->node_args_off[u];
        if (cur_c < ar) {
          u32 child = eg->arg_pool[aoff + cur_c];
          pf->dfs_stack[(sp - 1u) * 2u + 1u] = cur_c + 1u;
          pf->need_node[child] = eid_stamp;
          if (pf->cc_state[child] == 0u) {
            if (sp >= pf->cap_terms) { return 0u; }
            pf->dfs_stack[sp * 2u] = child;
            pf->dfs_stack[sp * 2u + 1u] = 0u;
            sp = sp + 1u;
          }
        } else {
          u32 sym = eg->node_sym[u];
          u32 res_idx = CPC_NONE_ID;
          if (ar == 1u) {
            res_idx = pf_push_cc_node(pf, 1u, sym, pf->cc_idx[eg->arg_pool[aoff]], 0u);
          } else {
            res_idx = pf_push_cc_node(pf, 2u, sym,
                                      pf->cc_idx[eg->arg_pool[aoff]],
                                      pf->cc_idx[eg->arg_pool[aoff + 1u]]);
            for (u32 j = 2u; j < ar && res_idx != CPC_NONE_ID; j = j + 1u) {
              res_idx = pf_push_cc_node(pf, 2u, CC01_CURRY_SYM, res_idx,
                                        pf->cc_idx[eg->arg_pool[aoff + j]]);
            }
          }
          if (res_idx == CPC_NONE_ID) { return 0u; }
          pf->cc_idx[u] = res_idx;
          pf->cc_state[u] = 2u;
          sp = sp - 1u;
        }
      }
    }
  }

  u32 n_nodes = pf->n_cc_nodes;
  u32 n_eqs = pf->n_out_eqs;
  u32 n_diseqs = mode_diseq ? 1u : 0u;
  if (n_nodes == 0u) { return 0u; }
  u32 total_words = 6u + 4u * n_nodes + 2u * n_eqs + 2u * n_diseqs;
  if (out_words == nullptr || total_words > out_cap_words) { return 0u; }

  out_words[0u] = CC01_MAGIC;
  out_words[1u] = n_nodes;
  out_words[2u] = n_eqs;
  out_words[3u] = n_diseqs;
  out_words[4u] = mode_diseq ? 0u : pf->cc_idx[lhs_eid];
  out_words[5u] = mode_diseq ? 0u : pf->cc_idx[rhs_eid];

  u32 pos = 6u;
  for (u32 i = 0u; i < 4u * n_nodes; i = i + 1u) {
    out_words[pos + i] = pf->cc_node_buf[i];
  }
  pos = pos + 4u * n_nodes;

  for (u32 k = 0u; k < n_eqs; k = k + 1u) {
    out_words[pos] = pf->cc_idx[pf->out_eq_lhs[k]];
    out_words[pos + 1u] = pf->cc_idx[pf->out_eq_rhs[k]];
    pos = pos + 2u;
  }
  if (mode_diseq) {
    out_words[pos] = pf->cc_idx[lhs_eid];
    out_words[pos + 1u] = pf->cc_idx[rhs_eid];
  }

  pf->stat_cc01_emitted = pf->stat_cc01_emitted + 1ULL;
  return total_words;
}

static inline u32 pf_append_dedup_lit(i32 * out_lits, u32 len, u32 max_lits, i32 lit) {
  if (lit == 0) { return len; }
  for (u32 i = 0u; i < len; i = i + 1u) {
    if (out_lits[i] == lit) { return len; }
  }
  if (len < max_lits) {
    out_lits[len] = lit;
    return len + 1u;
  }
  return len;
}

u32 pf_extract_conflict_clause(const ProofForest * pf, i32 diseq_lit,
                               i32 * out_lits, u32 max_lits) {
  u32 len = 0u;
  for (u32 k = 0u; k < pf->n_out_eqs; k = k + 1u) {
    i32 eq_lit = pf->out_eq_lit[k];
    if (eq_lit != 0) {
      len = pf_append_dedup_lit(out_lits, len, max_lits, -eq_lit);
    }
  }
  if (diseq_lit != 0) {
    len = pf_append_dedup_lit(out_lits, len, max_lits, -diseq_lit);
  }
  return len;
}

} // namespace sundance
"

def proof_forest_fns : List Fn :=
  proof_forest_a_fns ++ proof_forest_b_fns

theorem proof_forest_fns_wf : ∀ f ∈ proof_forest_fns, f.Wf := fun f hf => by
  rcases List.mem_append.mp hf with h | h
  · exact proof_forest_a_fns_wf f h
  · exact proof_forest_b_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src
