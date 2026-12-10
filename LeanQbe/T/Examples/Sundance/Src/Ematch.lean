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
# `Sundance.Src.Ematch`: Iterative Multi-Trigger E-Matching Engine (`P1-3`)

Data-pure `C0++` iterative worklist multi-trigger E-matching engine (`0` recursion, `0` per-branch
`HashMap` cloning!):
- Flat `PatNode` (`PAT_VAR`, `PAT_GROUND`, `PAT_APP`) & `MultiTrigger` arenas plus iterative
  post-order DAG pattern compiler (`ematch_compile_dag_pat`).
- Explicit `MatchFrame` choice-point stack + `bind_trail` incremental variable-binding undo over
  `cur_subst[]`, walking circular equivalence-class `class_next` rings on bound targets.
- Congruence-canonical deduplication via open-addressed `FxSet` of `(quant_id, subst_hash)` backed
  by exact canonical root comparison over `subst_buf[]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

cpp0_header! "sundance_p1_3_ematch.hpp" "
#ifndef SUNDANCE_P1_3_EMATCH_HPP
#define SUNDANCE_P1_3_EMATCH_HPP

#include \"sundance_p1_3_egraph.hpp\"

namespace sundance {

static constexpr u32 PAT_VAR    = 0u;
static constexpr u32 PAT_GROUND = 1u;
static constexpr u32 PAT_APP    = 2u;
static constexpr u32 MAX_EMATCH_VARS = 32u;

struct PatNode {
  u32 kind;
  u32 sym_or_var;
  u32 arity;
  u32 children_off;
};

struct MultiTrigger {
  u32 quant_id;
  u32 n_vars;
  u32 n_pats;
  u32 pats_off;
};

struct MatchTask {
  u32 pat_id;
  u32 target_eid;
};

struct MatchFrame {
  u32 saved_task_top;
  u32 saved_bind_top;
  u32 pat_id;
  u32 target_root;
  u32 cur_cand;
  u32 start_cand;
  u32 started;
  u32 _pad;
};

_Static_assert(sizeof(PatNode) == 16, \"PatNode must be 16B\");
_Static_assert(sizeof(MultiTrigger) == 16, \"MultiTrigger must be 16B\");
_Static_assert(sizeof(MatchTask) == 8, \"MatchTask must be 8B\");
_Static_assert(sizeof(MatchFrame) == 32, \"MatchFrame must be 32B\");

struct EmatchEngine {
  PatNode * pats;
  u32 * pat_pool;
  MultiTrigger * triggers;
  u64 * dedup_hashes;
  u32 * dedup_match_idx;
  u32 * subst_buf;
  u32 * match_qids;
  u32 * match_offs;
  u32 * match_nvars;

  u32 * cur_subst;
  u32 * bind_trail;
  MatchTask * task_stack;
  MatchFrame * frame_stack;
  u32 * compile_stack;
  u32 * dag_to_pat;
  u32 * dag_has_var;

  u32 n_pats;
  u32 cap_pats;
  u32 n_pat_pool;
  u32 cap_pat_pool;
  u32 n_triggers;
  u32 cap_triggers;
  u32 dedup_cap;
  u32 dedup_mask;
  u32 n_matches;
  u32 cap_matches;
  u32 n_subst_words;
  u32 cap_subst_words;
  u32 cap_tasks;
  u32 cap_frames;
  u32 cap_dag_nodes;

  u64 stat_matches;
};

bool ematch_init(EmatchEngine * em, ArenaBump * ab, u32 cap_pats,
                 u32 cap_triggers, u32 cap_matches, u32 cap_dag_nodes);
u32 ematch_add_var_pat(EmatchEngine * em, u32 var_idx);
u32 ematch_add_ground_pat(EmatchEngine * em, u32 ground_eid);
u32 ematch_add_app_pat(EmatchEngine * em, u32 sym_id, const u32 * child_pats, u32 arity);
u32 ematch_compile_dag_pat(EmatchEngine * em, const DagView * d, Egraph * eg,
                           u32 pat_tid, const u32 * var_syms, u32 n_vars);
u32 ematch_add_trigger(EmatchEngine * em, u32 quant_id, u32 n_vars,
                       const u32 * root_pats, u32 n_root_pats);
u32 ematch_run_trigger(EmatchEngine * em, const Egraph * eg, u32 trig_id, u32 max_new);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) ematch "
#include \"sundance_p1_3_ematch.hpp\"

namespace sundance {

bool ematch_init(EmatchEngine * em, ArenaBump * ab, u32 cap_pats,
                 u32 cap_triggers, u32 cap_matches, u32 cap_dag_nodes) {
  if (cap_pats < 16u) { cap_pats = 16u; }
  if (cap_triggers < 8u) { cap_triggers = 8u; }
  if (cap_matches < 16u) { cap_matches = 16u; }
  if (cap_dag_nodes < 16u) { cap_dag_nodes = 16u; }
  u32 cap_pool = cap_pats * 4u;
  u32 dedup_cap = next_pow2_u32(cap_matches * 4u);
  u32 cap_subst = cap_matches * 8u;
  u32 cap_tasks = cap_pats * 4u;
  u32 cap_frames = cap_pats * 2u;

  em->pats = reinterpret_cast<PatNode *>(
      ab->alloc_bytes(static_cast<u64>(cap_pats) * sizeof(PatNode), 8ULL));
  em->pat_pool = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_pool * 4ULL, 4ULL));
  em->triggers = reinterpret_cast<MultiTrigger *>(
      ab->alloc_bytes(static_cast<u64>(cap_triggers) * sizeof(MultiTrigger), 8ULL));
  em->dedup_hashes = reinterpret_cast<u64 *>(ab->alloc_bytes(dedup_cap * 8ULL, 8ULL));
  em->dedup_match_idx = reinterpret_cast<u32 *>(ab->alloc_bytes(dedup_cap * 4ULL, 4ULL));
  em->subst_buf = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_subst * 4ULL, 4ULL));
  em->match_qids = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_matches * 4ULL, 4ULL));
  em->match_offs = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_matches * 4ULL, 4ULL));
  em->match_nvars = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_matches * 4ULL, 4ULL));
  em->cur_subst = reinterpret_cast<u32 *>(ab->alloc_bytes(MAX_EMATCH_VARS * 4ULL, 4ULL));
  em->bind_trail = reinterpret_cast<u32 *>(ab->alloc_bytes(MAX_EMATCH_VARS * 4ULL, 4ULL));
  em->task_stack = reinterpret_cast<MatchTask *>(
      ab->alloc_bytes(static_cast<u64>(cap_tasks) * sizeof(MatchTask), 8ULL));
  em->frame_stack = reinterpret_cast<MatchFrame *>(
      ab->alloc_bytes(static_cast<u64>(cap_frames) * sizeof(MatchFrame), 8ULL));
  em->compile_stack = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 8ULL, 4ULL));
  em->dag_to_pat = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 4ULL, 4ULL));
  em->dag_has_var = reinterpret_cast<u32 *>(ab->alloc_bytes(cap_dag_nodes * 4ULL, 4ULL));

  if (em->pats == nullptr || em->pat_pool == nullptr || em->triggers == nullptr ||
      em->dedup_hashes == nullptr || em->dedup_match_idx == nullptr ||
      em->subst_buf == nullptr || em->match_qids == nullptr || em->match_offs == nullptr ||
      em->match_nvars == nullptr || em->cur_subst == nullptr || em->bind_trail == nullptr ||
      em->task_stack == nullptr || em->frame_stack == nullptr ||
      em->compile_stack == nullptr || em->dag_to_pat == nullptr || em->dag_has_var == nullptr) {
    return false;
  }

  for (u32 i = 0u; i < dedup_cap; i = i + 1u) {
    em->dedup_match_idx[i] = CPC_NONE_ID;
  }

  em->n_pats = 0u;
  em->cap_pats = cap_pats;
  em->n_pat_pool = 0u;
  em->cap_pat_pool = cap_pool;
  em->n_triggers = 0u;
  em->cap_triggers = cap_triggers;
  em->dedup_cap = dedup_cap;
  em->dedup_mask = dedup_cap - 1u;
  em->n_matches = 0u;
  em->cap_matches = cap_matches;
  em->n_subst_words = 0u;
  em->cap_subst_words = cap_subst;
  em->cap_tasks = cap_tasks;
  em->cap_frames = cap_frames;
  em->cap_dag_nodes = cap_dag_nodes;
  em->stat_matches = 0ULL;
  return true;
}

u32 ematch_add_var_pat(EmatchEngine * em, u32 var_idx) {
  if (var_idx >= MAX_EMATCH_VARS || em->n_pats >= em->cap_pats) { return CPC_NONE_ID; }
  u32 id = em->n_pats;
  em->pats[id].kind = PAT_VAR;
  em->pats[id].sym_or_var = var_idx;
  em->pats[id].arity = 0u;
  em->pats[id].children_off = 0u;
  em->n_pats = id + 1u;
  return id;
}

u32 ematch_add_ground_pat(EmatchEngine * em, u32 ground_eid) {
  if (em->n_pats >= em->cap_pats) { return CPC_NONE_ID; }
  u32 id = em->n_pats;
  em->pats[id].kind = PAT_GROUND;
  em->pats[id].sym_or_var = ground_eid;
  em->pats[id].arity = 0u;
  em->pats[id].children_off = 0u;
  em->n_pats = id + 1u;
  return id;
}

u32 ematch_add_app_pat(EmatchEngine * em, u32 sym_id, const u32 * child_pats, u32 arity) {
  if (arity == 0u || em->n_pats >= em->cap_pats ||
      arity > em->cap_pat_pool - em->n_pat_pool) {
    return CPC_NONE_ID;
  }
  u32 poff = em->n_pat_pool;
  for (u32 i = 0u; i < arity; i = i + 1u) {
    em->pat_pool[poff + i] = child_pats[i];
  }
  em->n_pat_pool = poff + arity;
  u32 id = em->n_pats;
  em->pats[id].kind = PAT_APP;
  em->pats[id].sym_or_var = sym_id;
  em->pats[id].arity = arity;
  em->pats[id].children_off = poff;
  em->n_pats = id + 1u;
  return id;
}

u32 ematch_compile_dag_pat(EmatchEngine * em, const DagView * d, Egraph * eg,
                           u32 pat_tid, const u32 * var_syms, u32 n_vars) {
  if (pat_tid >= d->n_nodes || pat_tid >= em->cap_dag_nodes || n_vars > MAX_EMATCH_VARS) {
    return CPC_NONE_ID;
  }
  for (u32 i = 0u; i <= pat_tid; i = i + 1u) {
    em->dag_to_pat[i] = CPC_NONE_ID;
    em->dag_has_var[i] = 0u;
  }
  em->compile_stack[0u] = pat_tid;
  em->compile_stack[1u] = 0u;
  u32 sp = 1u;
  while (sp > 0u) {
    u32 tid = em->compile_stack[(sp - 1u) * 2u];
    u32 vis = em->compile_stack[(sp - 1u) * 2u + 1u];
    if (em->dag_to_pat[tid] != CPC_NONE_ID) {
      sp = sp - 1u;
      continue;
    }
    NodeRec const & nd = d->nodes[tid];
    u32 op = node_op(nd);
    u32 ar = node_ar(nd);
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      sp = sp - 1u;
      u32 v_idx = CPC_NONE_ID;
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        if (var_syms[v] == nd.a0) { v_idx = v; break; }
      }
      if (v_idx != CPC_NONE_ID) {
        em->dag_has_var[tid] = 1u;
        em->dag_to_pat[tid] = ematch_add_var_pat(em, v_idx);
      } else {
        if (nd.a0 < d->n_syms && sym_kind(d->syms[nd.a0]) == SYM_VAR) { return CPC_NONE_ID; }
        u32 geid = eg_import_dag_term(eg, d, tid);
        if (geid == CPC_NONE_ID) { return CPC_NONE_ID; }
        em->dag_to_pat[tid] = ematch_add_ground_pat(em, geid);
      }
    } else if (op == OP_SYM_APP && ar == AR_SYM_APP && nd.a1 > 1u) {
      u32 n_args = nd.a1 - 1u;
      if (vis == 0u) {
        em->compile_stack[(sp - 1u) * 2u + 1u] = 1u;
        for (u32 j = 0u; j < n_args; j = j + 1u) {
          u32 ctid = d->pool[nd.a0 + 1u + j];
          if (em->dag_to_pat[ctid] == CPC_NONE_ID && sp < em->cap_dag_nodes) {
            em->compile_stack[sp * 2u] = ctid;
            em->compile_stack[sp * 2u + 1u] = 0u;
            sp = sp + 1u;
          }
        }
        continue;
      } else {
        sp = sp - 1u;
        u32 any_var = 0u;
        for (u32 j = 0u; j < n_args; j = j + 1u) {
          u32 ctid = d->pool[nd.a0 + 1u + j];
          if (em->dag_to_pat[ctid] == CPC_NONE_ID) { return CPC_NONE_ID; }
          if (em->dag_has_var[ctid] != 0u) { any_var = 1u; }
        }
        if (any_var == 0u) {
          u32 geid = eg_import_dag_term(eg, d, tid);
          if (geid == CPC_NONE_ID) { return CPC_NONE_ID; }
          em->dag_to_pat[tid] = ematch_add_ground_pat(em, geid);
        } else {
          if (n_args > em->cap_dag_nodes - sp) { return CPC_NONE_ID; }
          u32 * tmp_cp = em->compile_stack + (sp * 2u);
          for (u32 j = 0u; j < n_args; j = j + 1u) {
            tmp_cp[j] = em->dag_to_pat[d->pool[nd.a0 + 1u + j]];
          }
          em->dag_has_var[tid] = 1u;
          em->dag_to_pat[tid] = ematch_add_app_pat(em, d->pool[nd.a0], tmp_cp, n_args);
        }
      }
    } else {
      sp = sp - 1u;
      if (!dag_term_is_closed(d, tid, eg->import_stack, eg->cap_dag_terms)) { return CPC_NONE_ID; }
      u32 geid = eg_import_dag_term(eg, d, tid);
      if (geid == CPC_NONE_ID) { return CPC_NONE_ID; }
      em->dag_to_pat[tid] = ematch_add_ground_pat(em, geid);
    }
    if (em->dag_to_pat[tid] == CPC_NONE_ID) { return CPC_NONE_ID; }
  }
  return em->dag_to_pat[pat_tid];
}

u32 ematch_add_trigger(EmatchEngine * em, u32 quant_id, u32 n_vars,
                       const u32 * root_pats, u32 n_root_pats) {
  if (n_vars == 0u || n_vars > MAX_EMATCH_VARS || n_root_pats == 0u ||
      em->n_triggers >= em->cap_triggers ||
      n_root_pats > em->cap_pat_pool - em->n_pat_pool) {
    return CPC_NONE_ID;
  }
  u32 poff = em->n_pat_pool;
  for (u32 i = 0u; i < n_root_pats; i = i + 1u) {
    em->pat_pool[poff + i] = root_pats[i];
  }
  em->n_pat_pool = poff + n_root_pats;
  u32 tid = em->n_triggers;
  em->triggers[tid].quant_id = quant_id;
  em->triggers[tid].n_vars = n_vars;
  em->triggers[tid].n_pats = n_root_pats;
  em->triggers[tid].pats_off = poff;
  em->n_triggers = tid + 1u;
  return tid;
}

static inline bool ematch_record_subst(EmatchEngine * em, const Egraph * eg,
                                       u32 quant_id, u32 n_vars) {
  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    if (em->cur_subst[v] == CPC_NONE_ID) { return false; }
  }
  u64 h = fx_mix64((static_cast<u64>(quant_id) << 32ULL) | static_cast<u64>(n_vars));
  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    u32 r = eg_find(eg, em->cur_subst[v]);
    h = fx_mix64(h ^ (static_cast<u64>(r) + 0x9E3779B97F4A7C15ULL));
  }
  u32 slot = static_cast<u32>(h) & em->dedup_mask;
  for (u32 step = 0u; step < em->dedup_cap; step = step + 1u) {
    u32 midx = em->dedup_match_idx[slot];
    if (midx == CPC_NONE_ID) {
      if (em->n_matches >= em->cap_matches ||
          n_vars > em->cap_subst_words - em->n_subst_words) {
        return false;
      }
      u32 m = em->n_matches;
      u32 soff = em->n_subst_words;
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        em->subst_buf[soff + v] = em->cur_subst[v];
      }
      em->n_subst_words = soff + n_vars;
      em->match_qids[m] = quant_id;
      em->match_offs[m] = soff;
      em->match_nvars[m] = n_vars;
      em->n_matches = m + 1u;
      em->dedup_hashes[slot] = h;
      em->dedup_match_idx[slot] = m;
      em->stat_matches = em->stat_matches + 1ULL;
      return true;
    }
    if (em->dedup_hashes[slot] == h && em->match_qids[midx] == quant_id &&
        em->match_nvars[midx] == n_vars) {
      u32 ex_off = em->match_offs[midx];
      bool same = true;
      for (u32 v = 0u; v < n_vars; v = v + 1u) {
        if (eg_find(eg, em->subst_buf[ex_off + v]) != eg_find(eg, em->cur_subst[v])) {
          same = false;
          break;
        }
      }
      if (same) { return false; }
    }
    slot = (slot + 1u) & em->dedup_mask;
  }
  return false;
}

u32 ematch_run_trigger(EmatchEngine * em, const Egraph * eg, u32 trig_id, u32 max_new) {
  if (trig_id >= em->n_triggers || eg->n_terms == 0u) { return 0u; }
  MultiTrigger const & tr = em->triggers[trig_id];
  u32 n_vars = tr.n_vars;
  if (tr.n_pats > em->cap_tasks) { return 0u; }

  for (u32 v = 0u; v < n_vars; v = v + 1u) {
    em->cur_subst[v] = CPC_NONE_ID;
  }
  u32 bind_top = 0u;
  u32 task_top = 0u;
  u32 frame_top = 0u;
  for (u32 k = 0u; k < tr.n_pats; k = k + 1u) {
    u32 idx = tr.n_pats - 1u - k;
    em->task_stack[task_top].pat_id = em->pat_pool[tr.pats_off + idx];
    em->task_stack[task_top].target_eid = CPC_NONE_ID;
    task_top = task_top + 1u;
  }

  u32 added = 0u;
  bool need_bt = false;
  u32 steps = 0u;
  u32 max_steps = (eg->n_terms + 4u) * (em->n_pats + 4u) * 64u;

  while (steps < max_steps) {
    steps = steps + 1u;
    if (need_bt) {
      bool resumed = false;
      while (frame_top > 0u && !resumed) {
        MatchFrame * fr = &em->frame_stack[frame_top - 1u];
        while (bind_top > fr->saved_bind_top) {
          bind_top = bind_top - 1u;
          em->cur_subst[em->bind_trail[bind_top]] = CPC_NONE_ID;
        }
        task_top = fr->saved_task_top;
        PatNode const & p = em->pats[fr->pat_id];
        u32 found_eid = CPC_NONE_ID;
        if (fr->target_root == CPC_NONE_ID) {
          while (fr->cur_cand < eg->n_terms) {
            u32 c = fr->cur_cand;
            fr->cur_cand = c + 1u;
            if (eg->node_arity[c] == p.arity && eg->node_sym[c] == p.sym_or_var) {
              found_eid = c;
              break;
            }
          }
        } else {
          u32 guard = 0u;
          while (guard <= eg->n_terms) {
            guard = guard + 1u;
            if (fr->started != 0u && fr->cur_cand == fr->start_cand) {
              break;
            }
            u32 c = fr->cur_cand;
            fr->started = 1u;
            fr->cur_cand = eg->class_next[c];
            if (eg->node_arity[c] == p.arity && eg->node_sym[c] == p.sym_or_var) {
              found_eid = c;
              break;
            }
          }
        }
        if (found_eid != CPC_NONE_ID && task_top + p.arity <= em->cap_tasks) {
          u32 poff = p.children_off;
          u32 aoff = eg->node_args_off[found_eid];
          for (u32 k = 0u; k < p.arity; k = k + 1u) {
            u32 j = p.arity - 1u - k;
            em->task_stack[task_top].pat_id = em->pat_pool[poff + j];
            em->task_stack[task_top].target_eid = eg->arg_pool[aoff + j];
            task_top = task_top + 1u;
          }
          resumed = true;
        } else {
          frame_top = frame_top - 1u;
        }
      }
      if (!resumed) { break; }
      need_bt = false;
    }

    if (task_top == 0u) {
      if (ematch_record_subst(em, eg, tr.quant_id, n_vars)) {
        added = added + 1u;
        if (max_new > 0u && added >= max_new) { break; }
      }
      need_bt = true;
      continue;
    }

    task_top = task_top - 1u;
    u32 pid = em->task_stack[task_top].pat_id;
    u32 teid = em->task_stack[task_top].target_eid;
    PatNode const & pat = em->pats[pid];
    if (pat.kind == PAT_VAR) {
      if (teid == CPC_NONE_ID || pat.sym_or_var >= n_vars) {
        need_bt = true;
      } else {
        u32 v = pat.sym_or_var;
        u32 prev = em->cur_subst[v];
        if (prev == CPC_NONE_ID) {
          em->cur_subst[v] = teid;
          em->bind_trail[bind_top] = v;
          bind_top = bind_top + 1u;
        } else if (eg_find(eg, prev) != eg_find(eg, teid)) {
          need_bt = true;
        }
      }
    } else if (pat.kind == PAT_GROUND) {
      if (teid != CPC_NONE_ID && eg_find(eg, pat.sym_or_var) != eg_find(eg, teid)) {
        need_bt = true;
      }
    } else {
      if (frame_top >= em->cap_frames) {
        need_bt = true;
      } else {
        u32 troot = (teid == CPC_NONE_ID) ? CPC_NONE_ID : eg_find(eg, teid);
        MatchFrame * nfr = &em->frame_stack[frame_top];
        nfr->saved_task_top = task_top;
        nfr->saved_bind_top = bind_top;
        nfr->pat_id = pid;
        nfr->target_root = troot;
        nfr->cur_cand = (troot == CPC_NONE_ID) ? 0u : troot;
        nfr->start_cand = (troot == CPC_NONE_ID) ? 0u : troot;
        nfr->started = 0u;
        nfr->_pad = 0u;
        frame_top = frame_top + 1u;
        need_bt = true;
      }
    }
  }
  return added;
}

} // namespace sundance
"

end

end LeanQbe.T.Examples.Sundance.Src
