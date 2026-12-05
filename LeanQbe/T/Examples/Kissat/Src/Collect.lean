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
# Kissat C0 Sparse Garbage Collection, Rewatching & Reason Marking (`Src/Collect.lean`)

Mirrors upstream `kissat/src/collect.c, trail.c` (`15` live functions, DAG level `L2`):
- `kissat_collect_lit_rank` (R4: `kissat_collect_lit_rank`)
- `kissat_flush_binary_watches_range` (R4: `kissat_flush_binary_watches_range`)
- `kissat_rewatch_clauses_range` (R4: `kissat_rewatch_clauses_range`)
- `kissat_rewatch_arena_impl` (R4: `kissat_rewatch_arena_impl`)
- `kissat_flush_binary_watches_impl` (R4: `kissat_flush_binary_watches_impl`)
- `kissat_flush_binary_watches` (R4: `kissat_flush_binary_watches`)
- `kissat_sparse_sweep_clause` (R4: `kissat_sparse_sweep_clause`)
- `kissat_rewatch_arena` (R4: `kissat_rewatch_arena`)
- `kissat_move_redundant_pass2` (R4: `kissat_move_redundant_pass2`)
- `kissat_move_redundant_buffered` (R4: `kissat_move_redundant_buffered`)
- `kissat_move_redundant_clauses_to_end` (R4: `kissat_move_redundant_clauses_to_end`)
- `kissat_sparse_collect_impl` (R4: `kissat_sparse_collect_impl`)
- `kissat_mark_reason_clauses_impl` (R4: `kissat_mark_reason_clauses_impl`)
- `kissat_sparse_collect` (R4: `kissat_sparse_collect`)
- `kissat_mark_reason_clauses` (R4: `kissat_mark_reason_clauses`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Collect

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! collect "#include \"kissat_internal.h\"

extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_defrag_vectors_impl(FullHdr *h);
extern bool kissat_push_watch_impl(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_pop_watch(FullHdr *h, u32 lit, u32 cnt);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);

u64 kissat_collect_lit_rank(i8 *vals, u32 *lvl, u32 l) {
  i8 v = vals[l];
  if (v == (i8)0) { return 0x200000000ULL; }
  if (v > (i8)0) { return 0x100000000ULL | (u64)(~lvl[l >> 1]); }
  return (u64)lvl[l >> 1];
}

void kissat_flush_binary_watches_range(FullHdr *h, u64 keep_large_before) {
  u64 nlits = h->cur_vars << 1;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *seen = (u32 *)h->wsort;
  bool prop_done = (h->propagated >= h->trail_end);
  u64 s0 = 0ULL;
  while (s0 < nlits) { seen[s0] = 0xFFFFFFFFu; s0 = s0 + 1ULL; }
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) { l = l + 1ULL; continue; }
    bool lfix = (lvl[l >> 1] == 0u &&
      (vals[l] > (i8)0 || (prop_done && vals[l] < (i8)0)));
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        bool ofix = ((u64)ot < nlits && lvl[ot >> 1] == 0u &&
          (vals[ot] > (i8)0 || (prop_done && vals[ot] < (i8)0)));
        if (lfix || ofix) {
          if ((u64)l < (u64)ot && h->num_binary > 0ULL) {
            h->num_binary = h->num_binary - 1ULL;
          }
        } else if (!lfix) {
          if ((u64)ot < nlits && seen[ot] == (u32)l) {
            if ((u64)l < (u64)ot && h->num_binary > 0ULL) {
              h->num_binary = h->num_binary - 1ULL;
            }
          } else {
            if ((u64)ot < nlits) { seen[ot] = (u32)l; }
            wstk[q] = w0; q = q + 1ULL;
          }
        }
        p = p + 1ULL;
      } else {
        if (p + 1ULL < end) {
          u32 cr = wstk[p + 1ULL];
      // -- local bugfix: (cyber-v2 P2 C40) skip dedup rewrite on root-fixed literal l.
          if (!lfix && keep_large_before > 0ULL && (u64)cr < keep_large_before) {
            wstk[q] = w0; wstk[q + 1ULL] = cr; q = q + 2ULL;
          }
        }
        p = p + 2ULL;
      }
    }
    u64 k = q;
    while (k < end) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    wvec[(l << 1) + 1ULL] = (u32)(q - off);
    h->wusable = h->wusable + (end - q);
    l = l + 1ULL;
  }
  if ((h->wlen > 262144ULL || h->wlen * 4ULL >= h->wcap * 3ULL) &&
      h->wusable * 4ULL >= h->wlen * 3ULL) {
    kissat_defrag_vectors_impl(h);
  }
}

bool kissat_rewatch_clauses_range(FullHdr *h, u64 start, u64 dst) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u64 p = start;
  while (p < dst) {
    u32 sz = ar[p + 2ULL];
    if (sz >= 3u) {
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
    }
    ar[p + 1ULL] = 2u;
    u32 l0 = ar[p + 3ULL]; u32 l1 = ar[p + 4ULL];
    if (!kissat_push_watch_impl(h, l0, l1 & PW_LIT_MASK, (u32)p, 2u) ||
        !kissat_push_watch_impl(h, l1, l0 & PW_LIT_MASK, (u32)p, 2u)) {
      h->oom = 1ULL; return false;
    }
    p = p + 3ULL + (u64)sz;
  }
  return true;
}

bool kissat_rewatch_arena_impl(FullHdr *h, u64 dst) {
  return kissat_rewatch_clauses_range(h, 0ULL, dst);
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

void kissat_flush_large_connected(FullHdr *h) {
  u64 nlits = h->cur_vars << 1;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) {
      wvec[l << 1] = 0u;
      l = l + 1ULL;
      continue;
    }
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        wstk[q] = w0; q = q + 1ULL;
        p = p + 1ULL;
      } else {
        p = p + 2ULL;
      }
    }
    u64 k = q;
    while (k < end) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    if (q == off) {
      wvec[l << 1] = 0u;
      wvec[(l << 1) + 1ULL] = 0u;
    } else {
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
    }
    h->wusable = h->wusable + (end - q);
    l = l + 1ULL;
  }
  if ((h->wlen > 262144ULL || h->wlen * 4ULL >= h->wcap * 3ULL) &&
      h->wusable * 4ULL >= h->wlen * 3ULL) {
    kissat_defrag_vectors_impl(h);
  }
}

void kissat_flush_large_watches_dedup(FullHdr *h) {
  u64 nlits = h->cur_vars << 1;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *fl = (u32 *)h->flags;
  u8 *lm = (u8 *)h->lit_mark;
  u64 z = 0ULL;
  while (z < nlits) { lm[z] = (u8)0; z = z + 1ULL; }
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) {
      wvec[l << 1] = 0u;
      l = l + 1ULL;
      continue;
    }
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        if ((u64)ot < nlits && lm[ot] != (u8)0) {
          if (l < (u64)ot) {
            if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
            fl[l >> 1] = fl[l >> 1] | FL_ELIM_C;
            fl[ot >> 1] = fl[ot >> 1] | FL_ELIM_C;
          }
        } else {
          if ((u64)ot < nlits) { lm[ot] = (u8)1; }
          wstk[q] = w0; q = q + 1ULL;
        }
        p = p + 1ULL;
      } else {
        p = p + 2ULL;
      }
    }
    u64 c = off;
    while (c < q) {
      u32 ot = wstk[c] & PW_LIT_MASK;
      if ((u64)ot < nlits) { lm[ot] = (u8)0; }
      c = c + 1ULL;
    }
    u64 k = q;
    while (k < end) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    if (q == off) {
      wvec[l << 1] = 0u;
      wvec[(l << 1) + 1ULL] = 0u;
    } else {
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
    }
    h->wusable = h->wusable + (end - q);
    l = l + 1ULL;
  }
  if ((h->wlen > 262144ULL || h->wlen * 4ULL >= h->wcap * 3ULL) &&
      h->wusable * 4ULL >= h->wlen * 3ULL) {
    kissat_defrag_vectors_impl(h);
  }
}

void kissat_flush_elim_large_clauses(FullHdr *h) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u64 nlits = h->cur_vars << 1;
  u64 p = 0ULL;
  while (p < h->arena_len) {
    u32 hdr = ar[p];
    u32 sz = ar[p + 2ULL];
    u64 np = (u64)kissat_arena_next(h, (u32)p);
    if ((hdr & PH_GARB) == 0u && sz >= 3u && p + 3ULL + (u64)sz <= h->arena_len) {
      bool drop = false;
      u32 k = 0u;
      while (k < sz) {
        u32 lit = ar[p + 3ULL + (u64)k];
        if ((u64)lit < nlits && (vals[lit] > (i8)0 || (fl[lit >> 1] & FL_ELIM) != 0u)) {
          drop = true; break;
        }
        k = k + 1u;
      }
      if (drop) {
        ar[p] = hdr | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
        if ((hdr & PH_RED) != 0u) {
          if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
        }
        else { if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; } }
      }
    }
    if (np <= p) { break; }
    p = np;
  }
}

void kissat_flush_binary_watches_impl(FullHdr *h) {
  u64 nlits = h->cur_vars << 1;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *seen = (u32 *)h->wsort;
  bool prop_done = (h->propagated >= h->trail_end);
  u64 si = 0ULL;
  while (si < nlits) { seen[si] = 0xFFFFFFFFu; si = si + 1ULL; }
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) {
      wvec[l << 1] = 0u;
      l = l + 1ULL;
      continue;
    }
    bool lsat = (lvl[l >> 1] == 0u && vals[l] > (i8)0);
    bool lfix = lsat || (prop_done && lvl[l >> 1] == 0u && vals[l] < (i8)0);
    u32 ltag = (u32)l;
    u32 lneg = ltag ^ 1u;
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        bool osat = ((u64)ot < nlits && lvl[ot >> 1] == 0u && vals[ot] > (i8)0);
        bool ofix = osat ||
          (prop_done && (u64)ot < nlits && lvl[ot >> 1] == 0u && vals[ot] < (i8)0);
        bool drop = lfix || ofix || ot == lneg ||
          ((u64)ot < nlits && seen[ot] == ltag);
        if (drop) {
          if (l < (u64)ot && h->num_binary > 0ULL) {
            h->num_binary = h->num_binary - 1ULL;
          }
        } else {
          if ((u64)ot < nlits) { seen[ot] = ltag; }
          wstk[q] = w0; q = q + 1ULL;
        }
        p = p + 1ULL;
      } else {
        p = p + 2ULL;
      }
    }
    u64 k = q;
    while (k < end) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    if (q == off) {
      wvec[l << 1] = 0u;
      wvec[(l << 1) + 1ULL] = 0u;
    } else {
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
    }
    h->wusable = h->wusable + (end - q);
    l = l + 1ULL;
  }
  if ((h->wlen > 262144ULL || h->wlen * 4ULL >= h->wcap * 3ULL) &&
      h->wusable * 4ULL >= h->wlen * 3ULL) {
    kissat_defrag_vectors(h);
  }
}

void kissat_flush_binary_watches(FullHdr *h) {
  kissat_flush_binary_watches_impl(h);
}

u64 kissat_sparse_sweep_clause(FullHdr *h, u64 src, u64 dst, u32 old_sz, bool at_root) {
  (void)at_root;
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *lvl = (u32 *)h->level;
  u64 cv = h->cur_vars;
  bool is_red = (ar[src] & PH_RED) != 0u;
  // -- local bugfix: (ablate) cache PH_RSN before dst write can clobber src header.
  bool is_rsn = (ar[src] & PH_RSN) != 0u;
  u32 new_sz = 0u;
  u32 i = 0u;
  while (i < old_sz) {
    u32 lit = ar[src + 3ULL + (u64)i];
    u32 v = lit >> 1;
    if ((u64)v < cv && lvl[v] == 0u && vals[lit] != (i8)0) {
      if (vals[lit] > (i8)0) { return 0xFFFFFFFFULL; }
    // -- local bugfix: (V2 WP-7) keep !is_rsn so inactive var cannot drop an active reason.
    } else if ((u64)v < cv && is_red && !is_rsn && (fl[v] & FL_ACTIVE) == 0u) {
      return 0xFFFFFFFFULL;
    } else {
      ar[dst + 3ULL + (u64)new_sz] = lit;
      new_sz = new_sz + 1u;
    }
    i = i + 1u;
  }
  if (new_sz == 0u) {
    // -- local bugfix: (V2 WP-7) backtrack to level 0 before returning 0xFFFFFFFEULL UNSAT.
    if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
    return 0xFFFFFFFEULL;
  }
  if (new_sz == 1u) {
    u32 ulit = ar[dst + 3ULL];
    if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
    if (vals[ulit] < (i8)0) { return 0xFFFFFFFEULL; }
    if (vals[ulit] == (i8)0) { kissat_assign_at_level(h, ulit, 0xFFFFFFFFu, 0u); return 1ULL; }
    return 0xFFFFFFFFULL;
  }
  if (new_sz == 2u) {
    u32 l0 = ar[dst + 3ULL]; u32 l1 = ar[dst + 4ULL];
    if (is_rsn) {
      u32 *rsns = (u32 *)h->reason;
      if ((u64)(l0 >> 1) < cv && (u64)rsns[l0 >> 1] == src) {
        rsns[l0 >> 1] = (l1 & PW_LIT_MASK) | PW_BIN_FLAG;
      } else if ((u64)(l1 >> 1) < cv && (u64)rsns[l1 >> 1] == src) {
        rsns[l1 >> 1] = (l0 & PW_LIT_MASK) | PW_BIN_FLAG;
      }
    }
    u32 b0 = (l1 & PW_LIT_MASK) | PW_BIN_FLAG;
    u32 b1 = (l0 & PW_LIT_MASK) | PW_BIN_FLAG;
    if (!kissat_push_watch(h, l0, b0, 0u, 1u)) {
      if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
      h->oom = 1ULL; return 0xFFFFFFFDULL;
    }
    if (!kissat_push_watch(h, l1, b1, 0u, 1u)) {
      kissat_pop_watch(h, l0, 1u);
      if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
      h->oom = 1ULL; return 0xFFFFFFFDULL;
    }
    h->num_binary = h->num_binary + 1ULL;
    return 0xFFFFFFFFULL;
  }
  return (u64)new_sz;
}

bool kissat_rewatch_arena(FullHdr *h, u64 dst) {
  return kissat_rewatch_arena_impl(h, dst);
}

void kissat_move_redundant_pass2(FullHdr *h, u64 mid, u64 rlen, u64 dst, u32 *buf) {
  u32 *ar = (u32 *)h->arena;
  u32 *rsns = (u32 *)h->reason;
  u64 cv = h->cur_vars;
  u64 rpos = 0ULL;
  while (rpos < rlen) {
    u32 hdr = buf[rpos];
    u32 sz = buf[rpos + 2ULL];
    u64 clen = 3ULL + (u64)sz;
    u64 od = mid + rpos;
    u64 k = 0ULL;
    while (k < clen) { ar[od + k] = buf[rpos + k]; k = k + 1ULL; }
    if ((hdr & PH_RSN) != 0u) {
      u32 v = buf[rpos + 1ULL];
      if ((u64)v < cv) { rsns[v] = (u32)od; }
    }
    ar[od] = hdr & (~PH_RSN);
    ar[od + 1ULL] = 2u;
    rpos = rpos + clen;
  }
  h->first_reducible = (mid < dst) ? mid : 0xFFFFFFFFULL;
}

void kissat_move_redundant_buffered(FullHdr *h, u64 first_red, u64 dst, u32 *buf) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *rsns = (u32 *)h->reason;
  u64 cv = h->cur_vars;
  u64 src = first_red;
  u64 idst = first_red;
  u64 rlen = 0ULL;
  while (src < dst) {
    u32 hdr = ar[src];
    u32 sz = ar[src + 2ULL];
    u64 clen = 3ULL + (u64)sz;
    if ((hdr & PH_RED) != 0u) {
      u64 k = 0ULL;
      while (k < clen) { buf[rlen + k] = ar[src + k]; k = k + 1ULL; }
      if ((hdr & PH_RSN) != 0u) {
        u32 i = 0u;
        bool found = false;
        while (i < sz) {
          u32 lit = ar[src + 3ULL + (u64)i]; u32 v = lit >> 1;
          // -- local bugfix: (upstream collect.c:131 C41) check rsns[v] == src so another
          // satisfied literal in the clause cannot hijack reason ownership (FrameCalc inv).
          if ((u64)v < cv && vals[lit] > (i8)0 && (u64)rsns[v] == src) {
            buf[rlen + 1ULL] = v; found = true; break;
          }
          i = i + 1u;
        }
        if (!found) { buf[rlen] = hdr & (~PH_RSN); }
      }
      rlen = rlen + clen;
    } else {
      if (idst != src) {
        u64 k = 0ULL;
        while (k < clen) { ar[idst + k] = ar[src + k]; k = k + 1ULL; }
        if ((hdr & PH_RSN) != 0u) {
          u32 i = 0u;
          while (i < sz) {
            u32 lit = ar[idst + 3ULL + (u64)i]; u32 v = lit >> 1;
            // -- local bugfix: (upstream collect.c:131 C41) check rsns[v] == src so another
            // satisfied literal in the clause cannot hijack reason ownership (FrameCalc inv).
            if ((u64)v < cv && vals[lit] > (i8)0 && (u64)rsns[v] == src) {
              rsns[v] = (u32)idst; break;
            }
            i = i + 1u;
          }
        }
      }
      ar[idst] = hdr & (~PH_RSN);
      idst = idst + clen;
    }
    src = src + clen;
  }
  kissat_move_redundant_pass2(h, idst, rlen, dst, buf);
}

void kissat_move_redundant_clauses_to_end(FullHdr *h, u64 first_red, u64 dst) {
  u32 *ar = (u32 *)h->arena;
  u64 p = first_red;
  u64 red_words = 0ULL;
  while (p < dst) {
    u32 hdr = ar[p]; u32 sz = ar[p + 2ULL];
    u64 clen = 3ULL + (u64)sz;
    if ((hdr & PH_RED) != 0u) { red_words = red_words + clen; }
    p = p + clen;
  }
  if (red_words == 0ULL) { h->first_reducible = 0xFFFFFFFFULL; return; }
  if (red_words <= h->scratch_cap) {
    kissat_move_redundant_buffered(h, first_red, dst, (u32 *)h->scratch_buf);
    return;
  }
  if (dst + red_words <= h->arena_cap) {
    kissat_move_redundant_buffered(h, first_red, dst, ar + dst);
    return;
  }
  p = first_red;
  while (p < dst) {
    u32 sz = ar[p + 2ULL];
    ar[p] = ar[p] & (~PH_RSN);
    p = p + 3ULL + (u64)sz;
  }
  h->first_reducible = first_red;
}

u64 kissat_sparse_collect_impl(FullHdr *h, bool use_first_red) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *rsns = (u32 *)h->reason;
  u64 cv = h->cur_vars;
  u64 alen = h->arena_len;
  bool at_root = (h->cur_level == 0ULL);
  u64 start = 0ULL;
  u64 pre_irred = 0ULL;
  u64 pre_garb = 0ULL;
  if ((use_first_red || (!at_root && h->unflushed == 0ULL)) &&
      h->first_reducible > 0ULL && h->first_reducible < alen) {
    u64 fp = h->first_reducible;
    u64 p = 0ULL;
    u64 cnt = 0ULL;
    u64 garb_w = 0ULL;
    bool pre_ok = true;
    while (p < fp) {
      if (p + 3ULL > fp) { pre_ok = false; break; }
      u32 hdr = ar[p]; u32 sz = ar[p + 2ULL];
      u64 np0 = (u64)kissat_arena_next(h, (u32)p);
      if ((hdr & PH_RED) != 0u || sz < 3u || np0 <= p || np0 > fp) {
        pre_ok = false; break;
      }
      if ((hdr & PH_GARB) != 0u) {
        garb_w = garb_w + 3ULL + (u64)sz;
      } else {
        cnt = cnt + 1ULL;
      }
      p = np0;
    }
    if (pre_ok && p == fp) {
      u64 cp0 = 0ULL;
      while (cp0 < fp) {
        u32 hdr = ar[cp0];
        u64 np0 = (u64)kissat_arena_next(h, (u32)cp0);
        if ((hdr & PH_RSN) != 0u) { ar[cp0] = hdr & (~PH_RSN); }
        cp0 = np0;
      }
      start = fp;
      pre_irred = cnt;
      pre_garb = garb_w;
    }
  }
  kissat_flush_binary_watches_range(h, start);
  u64 src = start;
  u64 dst = start;
  u64 first_red = 0xFFFFFFFFULL;
  u64 irred = pre_irred;
  u64 redd = 0ULL;
  bool has_irred_after_red = false;
  bool unsat = false;
  bool new_unit = false;
  while (src < alen) {
    if (src + 3ULL > alen) { break; }
    u32 hdr = ar[src]; u32 old_sz = ar[src + 2ULL];
    u64 nsrc = (u64)kissat_arena_next(h, (u32)src);
    if ((hdr & PH_GARB) != 0u || old_sz < 3u ||
        src + 3ULL + (u64)old_sz > alen) {
      src = nsrc; continue;
    }
    u64 st = kissat_sparse_sweep_clause(h, src, dst, old_sz, at_root);
    if (st == 0xFFFFFFFEULL) { unsat = true; break; }
    if (st == 0xFFFFFFFDULL) { break; }
    if (st == 1ULL) { new_unit = true; at_root = (h->cur_level == 0ULL); src = nsrc; continue; }
    if (st == 0xFFFFFFFFULL) { at_root = (h->cur_level == 0ULL); src = nsrc; continue; }
    u32 new_sz = (u32)st;
    u32 nhdr = hdr & (~(PH_SHRK | PH_RSN));
    ar[dst] = nhdr;
    ar[dst + 1ULL] = 2u;
    ar[dst + 2ULL] = new_sz;
    if ((hdr & PH_RSN) != 0u) {
      u32 i = 0u;
      while (i < new_sz) {
        u32 lit = ar[dst + 3ULL + (u64)i]; u32 v = lit >> 1;
        // -- local bugfix: (upstream collect.c:131 C41) check rsns[v] == src so another
        // satisfied literal in the clause cannot hijack reason ownership (FrameCalc inv).
        if ((u64)v < cv && vals[lit] > (i8)0 && (u64)rsns[v] == src) {
          rsns[v] = (u32)dst;
          if (!at_root && (first_red != 0xFFFFFFFFULL || (hdr & PH_RED) != 0u)) {
            ar[dst] = nhdr | PH_RSN;
          }
          break;
        }
        i = i + 1u;
      }
    }
    if ((hdr & PH_RED) != 0u) {
      if (first_red == 0xFFFFFFFFULL) { first_red = dst; }
      redd = redd + 1ULL;
    } else {
      if (first_red != 0xFFFFFFFFULL) { has_irred_after_red = true; }
      irred = irred + 1ULL;
    }
    dst = dst + 3ULL + (u64)new_sz;
    src = nsrc;
  }
  if (!unsat && h->oom == 0ULL && has_irred_after_red && first_red < dst) {
    kissat_move_redundant_clauses_to_end(h, first_red, dst);
  } else {
    h->first_reducible = first_red;
    if (!at_root && first_red < dst) {
      u64 cp = first_red;
      while (cp < dst) {
        u32 sz = ar[cp + 2ULL];
        ar[cp] = ar[cp] & (~PH_RSN);
        cp = cp + 3ULL + (u64)sz;
      }
    }
  }
  h->arena_len = dst;
  h->arena_garbage = pre_garb;
  h->num_irred = irred;
  h->num_redundant = redd;
  u32 *ll = (u32 *)h->last_learned;
  u64 li = 0ULL;
  while (li < 16ULL) { ll[li] = 0xFFFFFFFFu; li = li + 1ULL; }
  if (unsat) { return 2ULL; }
  if (h->oom != 0ULL) { return 3ULL; }
  if (!kissat_rewatch_clauses_range(h, start, dst)) { return 3ULL; }
  return new_unit ? 1ULL : 0ULL;
}

void kissat_mark_reason_clauses_impl(FullHdr *h, bool set_flag) {
  if (h->cur_level == 0ULL) { return; }
  u32 *trl = (u32 *)h->trail;
  u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason;
  u32 *ar = (u32 *)h->arena;
  u32 *ftrl = (u32 *)h->frame_trail;
  u64 cv = h->cur_vars;
  u64 alen = h->arena_len;
  u64 i = (u64)ftrl[1];
  while (i < h->trail_end) {
    u32 v = trl[i] >> 1;
    if ((u64)v < cv && lvl[v] > 0u) {
      u32 r = rsns[v];
      if (r < 0x80000000u && (u64)r + 3ULL <= alen) {
        if (set_flag) { ar[r] = ar[r] | PH_RSN; }
        else { ar[r] = ar[r] & (~PH_RSN); }
      }
    }
    i = i + 1ULL;
  }
}

u64 kissat_sparse_collect_reduce(FullHdr *h, bool from_first_red) {
  return kissat_sparse_collect_impl(h, from_first_red);
}

u64 kissat_sparse_collect(FullHdr *h) {
  return kissat_sparse_collect_impl(h, false);
}

void kissat_dense_collect(FullHdr *h) {
  u32 *ar = (u32 *)h->arena;
  u64 alen = h->arena_len;
  u64 src = 0ULL;
  u64 dst = 0ULL;
  u64 first_red = 0xFFFFFFFFULL;
  u64 irred = 0ULL;
  u64 redd = 0ULL;
  while (src < alen) {
    if (src + 3ULL > alen) { break; }
    u32 hdr = ar[src];
    u32 sz = ar[src + 2ULL];
    u64 nsrc = (u64)kissat_arena_next(h, (u32)src);
    if ((hdr & PH_GARB) != 0u) {
      src = nsrc;
      continue;
    }
    if (sz <= 1u || src + 3ULL + (u64)sz > alen) {
      src = nsrc;
      continue;
    }
    u32 nhdr = hdr & (~PH_SHRK);
    u32 srch = ar[src + 1ULL];
    if (dst != src) {
      ar[dst] = nhdr;
      ar[dst + 1ULL] = srch;
      ar[dst + 2ULL] = sz;
      u32 k = 0u;
      while (k < sz) {
        ar[dst + 3ULL + (u64)k] = ar[src + 3ULL + (u64)k];
        k = k + 1u;
      }
    } else {
      ar[dst] = nhdr;
    }
    if ((nhdr & PH_RED) != 0u) {
      if (first_red == 0xFFFFFFFFULL) { first_red = dst; }
      redd = redd + 1ULL;
    } else {
      irred = irred + 1ULL;
    }
    dst = dst + 3ULL + (u64)sz;
    src = nsrc;
  }
  h->arena_len = dst;
  h->arena_garbage = 0ULL;
  h->first_reducible = first_red;
  h->num_irred = irred;
  h->num_redundant = redd;
  u32 *ll = (u32 *)h->last_learned;
  u64 li = 0ULL;
  while (li < 16ULL) { ll[li] = 0xFFFFFFFFu; li = li + 1ULL; }
}

void kissat_mark_reason_clauses(FullHdr *h, bool set_flag) {
  kissat_mark_reason_clauses_impl(h, set_flag);
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Collect
