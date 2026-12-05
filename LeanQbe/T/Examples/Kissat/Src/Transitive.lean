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
# Kissat C0 Transitive Binary Implication Reduction (`Src/Transitive.lean`)

Mirrors upstream `kissat/src/transitive.c` (`3` live functions, DAG level `L3`):
- `kissat_transitive_reduce_literal` (R4: `kissat_transitive_reduce_literal`)
- `kissat_transitive_sort_candidates` (R4: `kissat_transitive_sort_candidates`)
- `kissat_transitive_reduction` (R4: `kissat_transitive_reduction`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Transitive

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! transitive "#include \"kissat_internal.h\"

extern void kissat_defrag_vectors(FullHdr *h);
extern void kissat_remove_binary_watch(FullHdr *h, u32 lit, u32 other);
extern bool kissat_prioritize_binaries(FullHdr *h);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern void kissat_add_ticks(FullHdr *h, u64 ticks);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);

bool kissat_transitive_reduce_literal(FullHdr *h, u32 src, bool stop_early) {
  i8 *vals = (i8 *)h->values;
  if (vals[src] != (i8)0) { return true; }
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *trl = (u32 *)h->trail; u64 nlits = h->cur_vars << 1;
  u64 off = (u64)wvec[(u64)src << 1]; u64 sz = (u64)wvec[((u64)src << 1) + 1ULL];
  u32 not_src = src ^ 1u; bool failed = false; u64 reduced = 0ULL;
  u64 src_ticks = 1ULL + ((sz + 31ULL) >> 5);
  kissat_add_ticks(h, src_ticks);
  h->ant_sz = (h->ant_sz > src_ticks) ? (h->ant_sz - src_ticks) : 0ULL;
  u64 p = off; u64 end = off + sz;
  while (p < end && !failed) {
    u32 w0 = wstk[p];
    if (w0 == 0xFFFFFFFFu) { p = p + 1ULL; continue; }
    if ((w0 & PW_BIN_FLAG) == 0u) {
      if (stop_early) { break; }
      p = p + 2ULL; continue;
    }
    u32 dst = w0 & PW_LIT_MASK;
    if ((u64)dst >= nlits || dst <= src || vals[dst] != (i8)0) { p = p + 1ULL; continue; }
    u64 ticks = 0ULL;
    u64 saved = h->trail_end; u64 prop = saved; bool trans = false;
    vals[not_src] = (i8)1; vals[src] = (i8)(-1); trl[saved] = not_src;
    h->trail_end = saved + 1ULL;
    while (!trans && !failed && prop < h->trail_end) {
      u32 lit = trl[prop]; prop = prop + 1ULL; u32 nl = lit ^ 1u;
      u64 loff = (u64)wvec[(u64)nl << 1];
      u64 lsz = (u64)wvec[((u64)nl << 1) + 1ULL];
      u64 lend = loff + lsz;
      ticks = ticks + 1ULL + ((lsz + 31ULL) >> 5);
      u64 q = loff;
      while (q < lend) {
        u32 qw = wstk[q];
        if (qw == 0xFFFFFFFFu) { q = q + 1ULL; continue; }
        if ((qw & PW_BIN_FLAG) == 0u) {
          if (stop_early) { break; }
          q = q + 2ULL;
          continue;
        }
        if (nl == src && q == p) { q = q + 1ULL; continue; }
        q = q + 1ULL;
        u32 ot = qw & PW_LIT_MASK;
        if (ot == dst) { trans = true; break; }
        if ((u64)ot < nlits) {
          if (vals[ot] < (i8)0) { failed = true; break; }
          if (vals[ot] == (i8)0 && h->trail_end < h->max_vars) {
            vals[ot] = (i8)1; vals[ot ^ 1u] = (i8)(-1);
            trl[h->trail_end] = ot; h->trail_end = h->trail_end + 1ULL;
          }
        }
      }
    }
    kissat_add_ticks(h, ticks);
    h->ant_sz = (h->ant_sz > ticks) ? (h->ant_sz - ticks) : 0ULL;
    while (h->trail_end > saved) {
      h->trail_end = h->trail_end - 1ULL; u32 ul = trl[h->trail_end];
      vals[ul] = (i8)0; vals[ul ^ 1u] = (i8)0;
    }
    if (trans) {
      kissat_remove_binary_watch(h, dst, src);
      u32 *fl = (u32 *)h->flags;
      fl[src >> 1] = fl[src >> 1] | FL_ELIM_C;
      fl[dst >> 1] = fl[dst >> 1] | FL_ELIM_C;
      wstk[p] = 0xFFFFFFFFu; reduced = reduced + 1ULL;
      h->trans_cnt = h->trans_cnt + 1ULL;
    }
    p = p + 1ULL;
    if (failed || h->ant_sz == 0ULL) { break; }
  }
  if (reduced > 0ULL) {
    u64 q = off; p = off;
    while (p < end) {
      u32 w0 = wstk[p];
      if (w0 == 0xFFFFFFFFu) { p = p + 1ULL; }
      else if ((w0 & PW_BIN_FLAG) != 0u) { wstk[q] = w0; q = q + 1ULL; p = p + 1ULL; }
      else if (p + 1ULL < end) {
        wstk[q] = w0; wstk[q + 1ULL] = wstk[p + 1ULL]; q = q + 2ULL; p = p + 2ULL;
      } else { p = p + 1ULL; }
    }
    u64 new_sz = q - off;
    while (q < end) { wstk[q] = 0xFFFFFFFFu; q = q + 1ULL; }
    wvec[((u64)src << 1) + 1ULL] = (u32)new_sz;
    h->wusable = h->wusable + reduced;
    if (h->num_binary >= reduced) { h->num_binary = h->num_binary - reduced; }
  }
  if (failed) { h->trans_cnt = h->trans_cnt + 1ULL; return kissat_assign_unit(h, src); }
  return true;
}

bool kissat_transitive_less(FullHdr *h, u32 a, u32 b) {
  u32 *fl = (u32 *)h->flags;
  // -- local bugfix: (upstream transitive.c:227,251 D1) probes stores var indices so compare
  // a, b directly instead of upstream IDX(a), IDX(b) shift that aliased pairs (2k, 2k+1).
  u32 i = a;
  u32 j = b;
  bool p = ((fl[i] & FL_TRANS) != 0u);
  bool q = ((fl[j] & FL_TRANS) != 0u);
  if (!p && q) { return true; }
  if (p && !q) { return false; }
  if (h->stable != 0ULL) {
    u64 *sc = (u64 *)h->score;
    u64 sa = sc[i];
    u64 sb = sc[j];
    if (sa < sb) { return true; }
    if (sa > sb) { return false; }
    return i < j;
  }
  u32 *qs = (u32 *)h->q_stamp;
  return qs[i] < qs[j];
}

void kissat_transitive_sort_candidates(FullHdr *h, u64 n) {
  if (n <= 1ULL) { return; }
  u32 *a = (u32 *)h->work_stk1;
  u32 *stk = (u32 *)h->work_stk2;
  u64 sp = 0ULL;
  u64 l = 0ULL;
  u64 r = n - 1ULL;
  if (r - l > 10ULL) {
    while (true) {
      u64 m = l + (r - l) / 2ULL;
      u32 t = a[m]; a[m] = a[r - 1ULL]; a[r - 1ULL] = t;
      if (kissat_transitive_less(h, a[r - 1ULL], a[l])) {
        t = a[l]; a[l] = a[r - 1ULL]; a[r - 1ULL] = t;
      }
      if (kissat_transitive_less(h, a[r], a[l])) {
        t = a[l]; a[l] = a[r]; a[r] = t;
      }
      if (kissat_transitive_less(h, a[r], a[r - 1ULL])) {
        t = a[r - 1ULL]; a[r - 1ULL] = a[r]; a[r] = t;
      }
      u64 l_part = l + 1ULL;
      u64 i_part = l_part - 1ULL;
      u64 j_part = r - 1ULL;
      u32 pivot = a[j_part];
      while (true) {
        while (true) {
          i_part = i_part + 1ULL;
          if (!kissat_transitive_less(h, a[i_part], pivot)) { break; }
        }
        while (true) {
          j_part = j_part - 1ULL;
          if (!kissat_transitive_less(h, pivot, a[j_part])) { break; }
          if (j_part == l_part) { break; }
        }
        if (i_part >= j_part) { break; }
        t = a[i_part]; a[i_part] = a[j_part]; a[j_part] = t;
      }
      t = a[i_part]; a[i_part] = a[r - 1ULL]; a[r - 1ULL] = t;
      u64 ll = 0ULL;
      u64 rr = 0ULL;
      if (i_part - l < r - i_part) {
        ll = i_part + 1ULL;
        rr = r;
        r = i_part - 1ULL;
      } else {
        ll = l;
        rr = i_part - 1ULL;
        l = i_part + 1ULL;
      }
      if (r - l > 10ULL) {
        stk[sp] = (u32)ll; stk[sp + 1ULL] = (u32)rr; sp = sp + 2ULL;
      } else if (rr - ll > 10ULL) {
        l = ll; r = rr;
      } else if (sp > 0ULL) {
        sp = sp - 2ULL;
        l = (u64)stk[sp]; r = (u64)stk[sp + 1ULL];
      } else {
        break;
      }
    }
  }
  u64 ii = n - 1ULL;
  while (ii > 0ULL) {
    if (kissat_transitive_less(h, a[ii], a[ii - 1ULL])) {
      u32 t = a[ii - 1ULL]; a[ii - 1ULL] = a[ii]; a[ii] = t;
    }
    ii = ii - 1ULL;
  }
  u64 k = 2ULL;
  while (k < n) {
    u32 pv = a[k];
    u64 jj = k;
    while (kissat_transitive_less(h, pv, a[jj - 1ULL])) {
      a[jj] = a[jj - 1ULL];
      jj = jj - 1ULL;
    }
    a[jj] = pv;
    k = k + 1ULL;
  }
}

u64 kissat_transitive_reduction(FullHdr *h, u64 tick_lim) {
  if (h->cur_level != 0ULL) { kissat_backtrack(h, 0ULL); }
  u64 cv = h->cur_vars;
  u64 saved_prob = h->probing;
  if (h->num_binary == 0ULL || tick_lim == 0ULL || cv == 0ULL) {
    return 1ULL;
  }
  h->probing = 1ULL;
  bool stop_early = kissat_prioritize_binaries(h);
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values;
  u32 *probes = (u32 *)h->work_stk1;
  u64 pn = 0ULL; u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & FL_ACTIVE) != 0u) {
      probes[pn] = (u32)v; pn = pn + 1ULL;
    }
    v = v + 1ULL;
  }
  if (pn > 1ULL) { kissat_transitive_sort_candidates(h, pn); }
  h->ant_sz = tick_lim + 1ULL;
  u64 res = 1ULL; u64 pi = pn;
  while (pi > 0ULL && h->ant_sz > 0ULL && h->oom == 0ULL && h->fuel > 0ULL) {
    pi = pi - 1ULL;
    u32 pv = probes[pi];
    fl[pv] = fl[pv] & (~FL_TRANS);
    if ((fl[pv] & FL_ACTIVE) == 0u) { continue; }
    if (vals[(u64)pv << 1] == (i8)0) {
      if (!kissat_transitive_reduce_literal(h, pv << 1, stop_early)) { res = 20ULL; break; }
      u64 p0 = kissat_search_propagate(h);
      if (p0 == 1ULL) { res = 20ULL; break; }
      if (p0 == 2ULL) { break; }
      if (h->ant_sz == 0ULL || h->oom != 0ULL || h->fuel == 0ULL) { break; }
    }
    if (vals[((u64)pv << 1) | 1ULL] == (i8)0) {
      if (!kissat_transitive_reduce_literal(h, (pv << 1) | 1u, stop_early)) { res = 20ULL; break; }
      u64 p1 = kissat_search_propagate(h);
      if (p1 == 1ULL) { res = 20ULL; break; }
      if (p1 == 2ULL) { break; }
    }
  }
  if (h->wusable * 2ULL > h->wcap) { kissat_defrag_vectors(h); }
  if (res == 1ULL &&
      h->inconsistent == 0ULL && h->oom == 0ULL && h->cur_level == 0ULL && h->unflushed > 0ULL) {
    if (kissat_flush_trail(h) == 20ULL) { res = 20ULL; }
  }
  h->probing = saved_prob;
  return res;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Transitive
