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

Mirrors upstream `kissat/src/dense.c, propdense.c` (`10` live functions, DAG level `L3`):
- `kissat_count_occurrences`
- `kissat_enter_dense_mode_extended`
- `kissat_enter_dense_mode` (R4: `kissat_enter_dense_mode`)
- `kissat_resume_sparse_nosort` (R4: `kissat_resume_sparse_nosort`)
- `kissat_resume_sparse_mode` (R4: `kissat_resume_sparse_mode`)
- `kissat_dense_propagate_literal` (R4: `kissat_dense_propagate_literal`)
- `kissat_dense_propagate` (R4: `kissat_dense_propagate`)
- `kissat_dense_propagate_unit` (R4: `kissat_dense_propagate_unit`)
- `kissat_dense_flush_units` (R4: `kissat_dense_flush_units`)
- `kissat_watch_large_clauses`-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! dense "
#include \"kissat_internal.h\"

extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern u64 kissat_flush_trail(FullHdr *h);
extern u64 kissat_sparse_collect(FullHdr *h);
extern u64 kissat_search_propagate(FullHdr *h);
extern void kissat_flush_binary_watches(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_sort_binary_watches(FullHdr *h);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern u64 kissat_collect_lit_rank(i8 *vals, u32 *lvl, u32 l);
extern bool kissat_push_watch_impl(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);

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

bool kissat_enter_dense_mode_extended(FullHdr *h, bool connect_large) {
  if (h->cur_level != 0ULL) { kissat_backtrack(h, 0ULL); }
  if (h->oom != 0ULL) { return false; }
  if (h->dense_mode != 0ULL) { return true; }
  bool had_unfl = (h->unflushed > 0ULL);
  if (kissat_flush_trail(h) != 1ULL) { return false; }
  if (had_unfl) {
    u64 sr_d = kissat_sparse_collect(h);
    if (sr_d == 2ULL) { h->inconsistent = 1ULL; return false; }
    if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; return false; }
    if (kissat_flush_trail(h) != 1ULL) { return false; }
    h->unflushed = 0ULL;
  }
  kissat_flush_binary_watches(h);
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

bool kissat_enter_dense_mode(FullHdr *h) {
  return kissat_enter_dense_mode_extended(h, true);
}

u64 kissat_resume_sparse_nosort(FullHdr *h) {
  h->dense_mode = 0ULL;
  while (true) {
    u64 sr = kissat_sparse_collect(h);
    if (sr == 2ULL) { h->inconsistent = 1ULL; return 20ULL; }
    if (sr == 3ULL) { return 0ULL; }
    if (sr == 0ULL) { h->unflushed = 0ULL; }
    if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; return 20ULL; }
    if (sr == 0ULL) { break; }
  }
  return 1ULL;
}

u64 kissat_resume_sparse_mode(FullHdr *h) {
  u64 rr = kissat_resume_sparse_nosort(h);
  if (rr == 1ULL) { kissat_sort_binary_watches(h); }
  return rr;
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
      kissat_assign_at_level(h, ot, 0xFFFFFFFFu, 0u);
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
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    } else if (unass == 0u) {
      h->inconsistent = 1ULL;
      return false;
    } else if (unass == 1u) {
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
      ar[cr] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    }
  }
  return true;
}

bool kissat_dense_flush_units(FullHdr *h) {
  u32 *trl = (u32 *)h->trail;
  u64 q = h->propagated;
  while (q < h->trail_end && h->inconsistent == 0ULL) {
    u32 lit = trl[q];
    q = q + 1ULL;
    if (!kissat_dense_propagate_unit(h, lit)) { return false; }
  }
  h->propagated = (q <= h->trail_end) ? q : h->trail_end;
  return h->inconsistent == 0ULL;
}

void kissat_watch_large_clauses(FullHdr *h) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u64 p = 0ULL;
  while (p < h->arena_len) {
    u32 hdr = ar[p];
    u32 sz = ar[p + 2ULL];
    u64 np = (u64)kissat_arena_next(h, (u32)p);
    if ((hdr & PH_GARB) == 0u && sz >= 3u && p + 3ULL + (u64)sz <= h->arena_len) {
      u32 i0 = 0u; u64 r0 = kissat_collect_lit_rank(vals, lvl, ar[p + 3ULL]);
      u32 i = 1u;
      while (i < sz) {
        u64 rk = kissat_collect_lit_rank(vals, lvl, ar[p + 3ULL + (u64)i]);
        if (rk > r0) { r0 = rk; i0 = i; }
        i = i + 1u;
      }
      if (i0 != 0u) {
        u32 t = ar[p + 3ULL]; ar[p + 3ULL] = ar[p + 3ULL + (u64)i0];
        ar[p + 3ULL + (u64)i0] = t;
      }
      bool sie1 = (vals[ar[p + 3ULL]] >= (i8)0);
      u32 i1 = 1u;
      if (!sie1 || vals[ar[p + 4ULL]] < (i8)0) {
        u64 r1 = kissat_collect_lit_rank(vals, lvl, ar[p + 4ULL]);
        i = 2u;
        while (i < sz) {
          u32 li = ar[p + 3ULL + (u64)i];
          if (sie1 && vals[li] >= (i8)0) { i1 = i; break; }
          u64 rk = kissat_collect_lit_rank(vals, lvl, li);
          if (rk > r1) { r1 = rk; i1 = i; }
          i = i + 1u;
        }
      }
      if (i1 != 1u) {
        u32 t = ar[p + 4ULL]; ar[p + 4ULL] = ar[p + 3ULL + (u64)i1];
        ar[p + 3ULL + (u64)i1] = t;
      }
      ar[p + 1ULL] = 2u;
      u32 l0 = ar[p + 3ULL]; u32 l1 = ar[p + 4ULL];
      if (!kissat_push_watch_impl(h, l0, l1 & PW_LIT_MASK, (u32)p, 2u) ||
          !kissat_push_watch_impl(h, l1, l0 & PW_LIT_MASK, (u32)p, 2u)) {
        h->oom = 1ULL; return;
      }
    }
    if (np <= p) { break; }
    p = np;
  }
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Dense
