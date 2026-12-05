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
# Kissat C0 Dense Watch Mode Transition & Propagation (`Src/Dense.lean`)

Mirrors upstream `kissat/src/dense.c, propdense.c` (`11` live functions, DAG level `L3`):
- `kissat_count_occurrences`
- `kissat_enter_dense_mode_extended`
- `kissat_enter_dense_mode` (R4: `kissat_enter_dense_mode`)
- `kissat_resume_sparse_nosort` (R4: `kissat_resume_sparse_nosort`)
- `kissat_resume_sparse_mode` (R4: `kissat_resume_sparse_mode`)
- `kissat_dense_propagate_literal` (R4: `kissat_dense_propagate_literal`)
- `kissat_dense_propagate` (R4: `kissat_dense_propagate`)
- `kissat_dense_propagate_unit` (R4: `kissat_dense_propagate_unit`)
- `kissat_dense_flush_units` (R4: `kissat_dense_flush_units`)
- `kissat_watch_large_clauses`
- `kissat_forward_mark_removed_clause`-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! dense "#include \"kissat_internal.h\"

extern void kissat_dec_clause_count(FullHdr *h, u32 hdr);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern void kissat_watch_large_clauses(FullHdr *h);
extern void kissat_flush_large_connected(FullHdr *h);
extern void kissat_flush_large_watches_dedup(FullHdr *h);
extern void kissat_flush_elim_large_clauses(FullHdr *h);
extern void kissat_flush_binary_watches(FullHdr *h);
extern u64 kissat_sparse_collect(FullHdr *h);

u64 kissat_count_occurrences(FullHdr *h, u32 lit, u64 cap) {
  u32 *wvec = (u32 *)h->watch_vec;
  u64 off = (u64)wvec[(u64)lit << 1];
  u64 sz = (u64)wvec[((u64)lit << 1) + 1ULL];
  if (sz == 0ULL) { return 0ULL; }
  u32 *wstk = (u32 *)h->watch_stk;
  u64 p = off;
  u64 end = off + sz;
  u64 cnt = 0ULL;
  while (p < end) {
    u32 w0 = wstk[p];
    if ((w0 & 0x80000000u) != 0u) { p = p + 1ULL; }
    else { p = p + 2ULL; }
    cnt = cnt + 1ULL;
    if (cnt > cap) { return cnt; }
  }
  return cnt;
}

bool kissat_enter_dense_mode_opts(FullHdr *h, bool connect_large, bool flush_bins) {
  if (h->cur_level != 0ULL) { kissat_backtrack(h, 0ULL); }
  if (h->oom != 0ULL) { return false; }
  if (h->dense_mode != 0ULL) { return true; }
  if (kissat_flush_trail(h) != 1ULL) { return false; }
  if (flush_bins) { kissat_flush_binary_watches(h); }
  else { kissat_flush_large_watches_dedup(h); }
  if (connect_large) {
    i8 *vals = (i8 *)h->values;
    u32 *ar = (u32 *)h->arena;
    u64 nlits = h->cur_vars << 1;
    u64 p = 0ULL;
    while (p < h->arena_len) {
      u32 hdr = ar[p]; u32 sz = ar[p + 2ULL];
      if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 3u) {
        bool sat = false;
        u32 k = 0u;
        while (k < sz) {
          u32 lit = ar[p + 3ULL + (u64)k];
          if ((u64)lit < nlits && vals[lit] > (i8)0) { sat = true; break; }
          k = k + 1u;
        }
        if (sat) {
          ar[p] = hdr | PH_GARB;
          h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
          if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
        } else {
          k = 0u;
          while (k < sz) {
            u32 lit = ar[p + 3ULL + (u64)k];
            if (!kissat_push_watch(h, lit, sz & PW_LIT_MASK, (u32)p, 2u)) {
              h->oom = 0ULL; kissat_sparse_collect(h); return false;
            }
            k = k + 1u;
          }
        }
      }
      p = (u64)kissat_arena_next(h, (u32)p);
    }
  }
  h->dense_mode = 1ULL;
  return true;
}

bool kissat_enter_dense_mode_extended(FullHdr *h, bool connect_large) {
  return kissat_enter_dense_mode_opts(h, connect_large, false);
}

bool kissat_enter_dense_mode_cong(FullHdr *h) {
  return kissat_enter_dense_mode_opts(h, false, true);
}

bool kissat_enter_dense_mode(FullHdr *h) {
  return kissat_enter_dense_mode_opts(h, true, false);
}

u64 kissat_resume_sparse_nosort(FullHdr *h) {
  h->dense_mode = 0ULL;
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  kissat_flush_large_connected(h);
  kissat_watch_large_clauses(h);
  if (h->oom != 0ULL) { return 0ULL; }
  h->propagated = 0ULL;
  if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->cur_level == 0ULL && h->unflushed > 0ULL) {
    u64 fr = kissat_flush_trail(h);
    if (fr == 20ULL) { return 20ULL; }
    if (fr != 1ULL) { return 0ULL; }
  }
  return 1ULL;
}

u64 kissat_resume_sparse_mode(FullHdr *h) {
  h->dense_mode = 0ULL;
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  kissat_flush_large_connected(h);
  kissat_flush_elim_large_clauses(h);
  kissat_watch_large_clauses(h);
  if (h->oom != 0ULL) { return 0ULL; }
  // -- local bugfix: (ablate D3 + P1-11) skip post-BVE bin sort; set inconsistent on UNSAT.
  h->propagated = 0ULL;
  if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->cur_level == 0ULL && h->unflushed > 0ULL) {
    u64 fr = kissat_flush_trail(h);
    if (fr == 20ULL) { return 20ULL; }
    if (fr != 1ULL) { return 0ULL; }
  }
  return 1ULL;
}

bool kissat_dense_propagate_literal(FullHdr *h, u32 lit) {
  u32 not_lit = lit ^ 1u; u64 nlits = h->cur_vars << 1;
  if ((u64)not_lit >= nlits) { return true; }
  i8 *vals = (i8 *)h->values;
  if (vals[not_lit] >= (i8)0) { return true; }
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u64 off = (u64)wvec[(u64)not_lit << 1];
  u64 end = off + (u64)wvec[((u64)not_lit << 1) + 1ULL];
  u64 p = off;
  while (p < end) {
    u32 w0 = wstk[p]; p = p + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 ot = w0 & PW_LIT_MASK;
      if ((u64)ot >= nlits || vals[ot] > (i8)0) { continue; }
      if (vals[ot] < (i8)0) {
        h->inconsistent = 1ULL; h->confl_type = 1ULL;
        h->confl_lit0 = (u64)not_lit; h->confl_lit1 = (u64)ot; return false;
      }
      u32 *fl_p = (u32 *)h->flags;
      if ((u64)(ot >> 1) < h->cur_vars && (fl_p[ot >> 1] & FL_ELIM) == 0u) {
        kissat_assign_at_level(h, ot, 0xFFFFFFFFu, 0u);
      }
      continue;
    }
    if (p >= end) { break; }
    u32 cr = wstk[p]; p = p + 1ULL;
    if ((u64)cr + 3ULL > h->arena_len) { continue; }
    u32 hdr = ar[cr]; u32 csz = ar[(u64)cr + 2ULL];
    if ((hdr & PH_GARB) != 0u || csz < 3u || (u64)cr + 3ULL + (u64)csz > h->arena_len) {
      continue;
    }
    bool sat = false; u32 non_false = 0u; u32 unit = 0xFFFFFFFFu; u32 i = 0u;
    while (i < csz) {
      u32 cl = ar[(u64)cr + 3ULL + (u64)i];
      if ((u64)cl < nlits) {
        i8 v = vals[cl];
        if (v > (i8)0) { sat = true; break; }
        if (v == (i8)0) {
          non_false = non_false + 1u; unit = cl;
          if (non_false > 1u) { break; }
        }
      }
      i = i + 1u;
    }
    if (sat) {
      kissat_dec_clause_count(h, hdr);
      if ((hdr & PH_RED) == 0u) {
        u32 *fl_s = (u32 *)h->flags;
        u32 mi = 0u;
        while (mi < csz) {
          u32 mv = ar[(u64)cr + 3ULL + (u64)mi] >> 1;
          if ((u64)mv < h->cur_vars && vals[(u64)mv << 1] == (i8)0) {
            fl_s[mv] = fl_s[mv] | FL_ELIM_C;
          }
          mi = mi + 1u;
        }
      }
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)csz;
      continue;
    }
    if (non_false == 0u) {
      h->inconsistent = 1ULL; h->confl_type = 2ULL; h->confl_ref = (u64)cr; return false;
    }
    if (non_false == 1u && vals[unit] == (i8)0) {
      kissat_assign_at_level(h, unit, 0xFFFFFFFFu, 0u);
    }
  }
  return true;
}

bool kissat_dense_propagate(FullHdr *h) {
  u32 *trl = (u32 *)h->trail;
  while (h->propagated < h->trail_end && h->inconsistent == 0ULL) {
    u32 lit = trl[h->propagated];
    h->propagated = h->propagated + 1ULL;
    if (!kissat_dense_propagate_literal(h, lit)) { return false; }
  }
  return h->inconsistent == 0ULL;
}

bool kissat_dense_propagate_unit(FullHdr *h, u32 lit) {
  u64 nlits = h->cur_vars << 1;
  i8 *vals = (i8 *)h->values;
  if ((u64)lit >= nlits || vals[lit] <= (i8)0) { return true; }
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 nl = lit ^ 1u;
  u64 off = (u64)wvec[(u64)nl << 1];
  u64 end = off + (u64)wvec[((u64)nl << 1) + 1ULL];
  u64 p = off;
  while (p < end) {
    u32 w0 = wstk[p];
    p = p + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 ot = w0 & PW_LIT_MASK;
      i8 vo = vals[ot];
      if (vo < (i8)0) { h->inconsistent = 1ULL; return false; }
      if (vo == (i8)0 && !kissat_assign_unit(h, ot)) { return false; }
      continue;
    }
    if (p >= end) { break; }
    u32 cr = wstk[p];
    p = p + 1ULL;
    u32 hdr = ar[cr];
    if ((hdr & PH_GARB) != 0u) { continue; }
    u32 sz = ar[(u64)cr + 2ULL];
    bool sat = false;
    u32 unass = 0u;
    u32 ulit = 0u;
    u32 k = 0u;
    while (k < sz) {
      u32 cl = ar[(u64)cr + 3ULL + (u64)k];
      i8 vl = vals[cl];
      if (vl > (i8)0) { sat = true; break; }
      if (vl == (i8)0) {
        unass = unass + 1u;
        if (unass > 1u) { break; }
        ulit = cl;
      }
      k = k + 1u;
    }
    if (sat) {
      kissat_dec_clause_count(h, hdr);
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    } else if (unass == 0u) {
      h->inconsistent = 1ULL;
      return false;
    } else if (unass == 1u) {
      kissat_dec_clause_count(h, hdr);
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      if (!kissat_assign_unit(h, ulit)) { return false; }
    }
  }
  off = (u64)wvec[(u64)lit << 1];
  end = off + (u64)wvec[((u64)lit << 1) + 1ULL];
  p = off;
  while (p < end) {
    u32 w0 = wstk[p];
    p = p + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) { continue; }
    if (p >= end) { break; }
    u32 cr = wstk[p];
    p = p + 1ULL;
    u32 hdr = ar[cr];
    if ((hdr & PH_GARB) != 0u) { continue; }
    u32 sz = ar[(u64)cr + 2ULL];
    bool sat = false;
    u32 k = 0u;
    while (k < sz) {
      if (vals[ar[(u64)cr + 3ULL + (u64)k]] > (i8)0) { sat = true; break; }
      k = k + 1u;
    }
    if (sat) {
      kissat_dec_clause_count(h, hdr);
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    }
  }
  return true;
}

bool kissat_dense_flush_units(FullHdr *h) {
  u64 prop0 = h->propagated;
  if (prop0 >= h->trail_end) { return h->inconsistent == 0ULL; }
  if (!kissat_dense_propagate(h)) { return false; }
  u32 *trl = (u32 *)h->trail;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u64 cv = h->cur_vars;
  u64 qend = h->trail_end;
  u64 ui = prop0;
  while (ui < qend) {
    u32 unit = trl[ui];
    ui = ui + 1ULL;
    if ((u64)unit >= (cv << 1)) { continue; }
    u64 off = (u64)wvec[(u64)unit << 1];
    u64 end = off + (u64)wvec[((u64)unit << 1) + 1ULL];
    if (off == end) { continue; }
    u64 p = off;
    u64 q = off;
    while (p < end) {
      u32 w0 = wstk[p];
      p = p + 1ULL;
      if ((w0 & PW_BIN_FLAG) != 0u) {
        wstk[q] = w0;
        q = q + 1ULL;
        continue;
      }
      if (p >= end) { break; }
      u32 cr = wstk[p];
      p = p + 1ULL;
      u32 hdr = ar[cr];
      if ((hdr & PH_GARB) == 0u) {
        kissat_dec_clause_count(h, hdr);
        u32 sz = ar[(u64)cr + 2ULL];
        if ((hdr & PH_RED) == 0u) {
          u32 k = 0u;
          while (k < sz) {
            u32 lk = ar[(u64)cr + 3ULL + (u64)k];
            if (lk != unit) {
              u32 uv = lk >> 1;
              if ((u64)uv < cv && vals[(u64)uv << 1] == (i8)0) {
                fl[uv] = fl[uv] | FL_ELIM_C;
              }
            }
            k = k + 1u;
          }
        }
        ar[cr] = hdr | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      }
    }
    if (q != end) {
      u64 z = q;
      while (z < end) { wstk[z] = 0xFFFFFFFFu; z = z + 1ULL; }
      wvec[((u64)unit << 1) + 1ULL] = (u32)(q - off);
      h->wusable = h->wusable + (end - q);
    }
  }
  return h->inconsistent == 0ULL;
}

void kissat_forward_mark_removed_clause(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u32 hdr = ar[cref];
  if ((hdr & (PH_GARB | PH_RED)) != 0u) { return; }
  u32 sz = ar[(u64)cref + 2ULL];
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u64 cv = h->cur_vars;
  u32 i = 0u;
  while (i < sz) {
    u32 uv = ar[(u64)cref + 3ULL + (u64)i] >> 1;
    if ((u64)uv < cv && vals[(u64)uv << 1] == (i8)0) {
      fl[uv] = fl[uv] | FL_ELIM_C;
    }
    i = i + 1u;
  }
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Dense
