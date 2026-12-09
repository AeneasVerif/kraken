/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab
meta import LeanQbe.T.Examples.Kissat.Src.Header

/-!
# Kissat C0 Literal Assignment, Phase Saving & Chronological Backtracking (`Src/Backtrack.lean`)

Mirrors upstream `kissat/src/assign.c, backtrack.c` (`6` live functions, DAG level `L1`):
- `kissat_assign_at_level` (R4: `kissat_assign_at_level`)
- `kissat_assign` (R4: `kissat_assign`)
- `kissat_update_target_and_best_phases` (R4: `kissat_update_target_and_best_phases`)
- `kissat_backtrack_without_updating_phases` (R4: `kissat_backtrack_without_updating_phases`)
- `kissat_backtrack` (R4: `kissat_backtrack`)
- `kissat_backtrack_after_conflict` (R4: `kissat_backtrack_after_conflict`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! backtrack "#include \"kissat_internal.h\"

extern void kissat_bubble_up(FullHdr *h, u32 v);
extern void kissat_bubble_down(FullHdr *h, u32 v);
extern void kissat_push_heap(FullHdr *h, u32 v);

void kissat_deactivate_variable(FullHdr *h, u32 v, u32 flag) {
  u64 cv = h->cur_vars;
  if ((u64)v >= cv) { return; }
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  bool was_active = ((fl[v] & FL_ACTIVE) != 0u);
  if (was_active && vals[(u64)v << 1] == (i8)0 && h->unassigned > 0ULL) {
    h->unassigned = h->unassigned - 1ULL;
  }
  fl[v] = (fl[v] & (~FL_ACTIVE)) | flag;
  u32 *qp = (u32 *)h->q_prev;
  u32 *qn = (u32 *)h->q_next;
  u32 *qs = (u32 *)h->q_stamp;
  u32 pv = qp[v];
  u32 nv = qn[v];
  if ((u64)pv < cv || (u64)nv < cv || h->q_first == (u64)v || h->q_last == (u64)v) {
    if (h->q_search_idx == (u64)v) {
      u32 srch = nv;
      if ((u64)srch >= cv) { srch = pv; }
      if ((u64)srch >= cv) {
        h->q_search_idx = 0xFFFFFFFFULL;
        h->q_search_stamp = 0ULL;
      } else {
        h->q_search_idx = (u64)srch;
        h->q_search_stamp = (u64)qs[srch];
      }
    }
    qp[v] = 0xFFFFFFFFu;
    qn[v] = 0xFFFFFFFFu;
    if ((u64)pv >= cv) { h->q_first = (u64)nv; } else { qn[pv] = nv; }
    if ((u64)nv >= cv) { h->q_last = (u64)pv; } else { qp[nv] = pv; }
  }
  u32 *ps = (u32 *)h->pos;
  u32 *hp = (u32 *)h->heap;
  u64 n__ = h->heap_len;
  u32 p__ = ps[v];
  if (n__ > 0ULL && n__ <= cv && (u64)p__ < n__ && hp[p__] == v) {
    u32 last__ = hp[n__ - 1ULL];
    h->heap_len = n__ - 1ULL;
    ps[v] = 0xFFFFFFFFu;
    if (last__ != v && (u64)last__ < cv) {
      hp[p__] = last__;
      ps[last__] = p__;
      kissat_bubble_up(h, last__);
      kissat_bubble_down(h, last__);
    }
  }
}

void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl) {
  u32 v = lit >> 1;
  if ((u64)v >= h->cur_vars || h->trail_end >= h->max_vars) { return; }
  i8 *vals = (i8 *)h->values;
  if (vals[lit] != (i8)0) { return; }
  i8 *ph = (i8 *)h->phases;
  u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason;
  u32 *trl = (u32 *)h->trail;
  u32 *tpos = (u32 *)h->trail_pos;
  u32 *fl = (u32 *)h->flags;
  vals[lit] = (i8)1;
  vals[lit ^ 1u] = (i8)(-1);
  if ((fl[v] & FL_ACTIVE) != 0u && h->unassigned > 0ULL) {
    h->unassigned = h->unassigned - 1ULL;
  }
  if (h->probing == 0ULL) {
    ph[v] = ((lit & 1u) != 0u) ? (i8)(-1) : (i8)1;
  }
  lvl[v] = alvl;
  if (alvl == 0u) {
    rsns[v] = 0xFFFFFFFFu;
    kissat_deactivate_variable(h, v, 0u);
    h->unflushed = h->unflushed + 1ULL;
  } else {
    rsns[v] = rsn;
  }
  tpos[v] = (u32)h->trail_end;
  trl[h->trail_end] = lit;
  h->trail_end = h->trail_end + 1ULL;
}

void kissat_assign(FullHdr *h, u32 lit, u32 rsn) {
  kissat_assign_at_level(h, lit, rsn, (u32)h->cur_level);
}

void kissat_update_target_and_best_phases(FullHdr *h) {
  if (h->probing != 0ULL || h->stable == 0ULL) { return; }
  i8 *vals = (i8 *)h->values;
  i8 *ptgt = (i8 *)h->phases_target;
  i8 *pbst = (i8 *)h->phases_best;
  u64 cv = h->cur_vars;
  u64 assigned = (cv > h->unassigned) ? (cv - h->unassigned) : 0ULL;
  if (assigned > h->target_assigned) {
    h->target_assigned = assigned;
    u64 k = 0ULL;
    while (k < cv) {
      i8 tv = vals[k << 1];
      if (tv != (i8)0) { ptgt[k] = tv; }
      k = k + 1ULL;
    }
  }
  if (assigned > h->best_assigned) {
    h->best_assigned = assigned;
    u64 k = 0ULL;
    while (k < cv) {
      i8 tv = vals[k << 1];
      if (tv != (i8)0) { pbst[k] = tv; }
      k = k + 1ULL;
    }
  }
}

void kissat_backtrack_without_updating_phases(FullHdr *h, u64 target_lvl) {
  if (h->cur_level <= target_lvl) { return; }
  u32 *ftrl = (u32 *)h->frame_trail;
  u64 tend = h->trail_end;
  u64 q = (u64)ftrl[target_lvl + 1ULL];
  if (q > tend) { q = tend; }
  u64 q_start = q;
  u64 p = q;
  u64 unass_add = 0ULL;
  if (h->stable != 0ULL) {
    i8 *vals = (i8 *)h->values;
    u32 *lvl = (u32 *)h->level;
    u32 *rsns = (u32 *)h->reason;
    u32 *trl = (u32 *)h->trail;
    u32 *tpos = (u32 *)h->trail_pos;
    u32 *fl = (u32 *)h->flags;
    u64 cv = h->cur_vars;
    while (p < tend) {
      u32 lit = trl[p];
      u32 v = lit >> 1;
      if ((u64)v < cv && (u64)lvl[v] <= target_lvl) {
        trl[q] = lit; tpos[v] = (u32)q; q = q + 1ULL;
      } else if ((u64)v < cv) {
        vals[lit] = (i8)0; vals[lit ^ 1u] = (i8)0;
        lvl[v] = 0u; rsns[v] = 0xFFFFFFFFu;
        if ((fl[v] & FL_ACTIVE) != 0u) { unass_add = unass_add + 1ULL; }
        kissat_push_heap(h, v);
      }
      p = p + 1ULL;
    }
  } else {
    i8 *vals = (i8 *)h->values;
    u32 *lvl = (u32 *)h->level;
    u32 *rsns = (u32 *)h->reason;
    u32 *trl = (u32 *)h->trail;
    u32 *tpos = (u32 *)h->trail_pos;
    u32 *qs = (u32 *)h->q_stamp;
    u32 *fl = (u32 *)h->flags;
    u64 cv = h->cur_vars;
    u64 q_stamp = h->q_search_stamp;
    u64 q_idx = h->q_search_idx;
    while (p < tend) {
      u32 lit = trl[p];
      u32 v = lit >> 1;
      if ((u64)v < cv && (u64)lvl[v] <= target_lvl) {
        trl[q] = lit; tpos[v] = (u32)q; q = q + 1ULL;
      } else if ((u64)v < cv) {
        vals[lit] = (i8)0; vals[lit ^ 1u] = (i8)0;
        lvl[v] = 0u; rsns[v] = 0xFFFFFFFFu;
        if ((fl[v] & FL_ACTIVE) != 0u) { unass_add = unass_add + 1ULL; }
        u64 sv = (u64)qs[v];
        if (sv > q_stamp) {
          q_idx = (u64)v; q_stamp = sv;
        }
      }
      p = p + 1ULL;
    }
    h->q_search_idx = q_idx;
    h->q_search_stamp = q_stamp;
  }
  h->unassigned = h->unassigned + unass_add;
  h->trail_end = q;
  if (h->propagated > q_start) { h->propagated = q_start; }
  if (h->propagated > q) { h->propagated = q; }
  h->cur_level = target_lvl;
}

void kissat_backtrack(FullHdr *h, u64 target_lvl) {
  if (h->cur_level <= target_lvl) { return; }
  kissat_update_target_and_best_phases(h);
  u64 saved_prob = h->probing;
  h->probing = 1ULL;
  kissat_backtrack_without_updating_phases(h, target_lvl);
  h->probing = saved_prob;
}

void kissat_backtrack_after_conflict(FullHdr *h, u64 target_lvl) {
  if (h->cur_level <= target_lvl) { return; }
  if (h->probing == 0ULL && h->stable != 0ULL) {
    u64 back = h->cur_level - 1ULL;
    if (back < h->max_vars) {
      h->probing = 1ULL;
      kissat_backtrack_without_updating_phases(h, back);
      h->probing = 0ULL;
      kissat_update_target_and_best_phases(h);
      if (target_lvl < back) {
        h->probing = 1ULL;
        kissat_backtrack_without_updating_phases(h, target_lvl);
        h->probing = 0ULL;
      }
      return;
    }
    kissat_update_target_and_best_phases(h);
  }
  u64 saved_prob = h->probing;
  h->probing = 1ULL;
  kissat_backtrack_without_updating_phases(h, target_lvl);
  h->probing = saved_prob;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Backtrack
