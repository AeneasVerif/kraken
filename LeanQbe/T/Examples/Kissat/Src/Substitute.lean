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
# Kissat C0 Equivalence Substitution & Tarjan SCC (`Src/Substitute.lean`)

Mirrors upstream `kissat/src/substitute.c` (`6` live functions, DAG level `L3`):
- `kissat_tarjan_pop_scc` (R4: `kissat_tarjan_pop_scc`)
- `kissat_determine_representatives` (R4: `kissat_determine_representatives`)
- `kissat_substitute_eliminate_vars` (R4: `kissat_substitute_eliminate_vars`)
- `kissat_substitute_binaries` (R4: `kissat_substitute_binaries`)
- `kissat_substitute_clauses` (R4: `kissat_substitute_clauses`)
- `kissat_substitute` (R4: `kissat_substitute`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Substitute

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! substitute "#include \"kissat_internal.h\"

extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_from_u64(u64 x);
extern u64 f64u_to_u64(u64 a);
extern u64 kissat_get_watermark4(FullHdr *h);
extern void kissat_set_watermark4(FullHdr *h, u64 v);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_deactivate_variable(FullHdr *h, u32 v, u32 flag);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern u64 kissat_new_binary_clause_raw(FullHdr *h, u32 a, u32 b);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern u64 kissat_get_watermark(FullHdr *h, u64 kind);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern void kissat_watch_large_clauses(FullHdr *h);
extern bool kissat_weaken_binary(FullHdr *h, u32 blk_lit, u32 other);

bool kissat_tarjan_pop_scc(FullHdr *h, u32 root_lit, u32 lit, u32 mark_root) {
  u32 *scc = (u32 *)h->work_stk1; u32 *repr = (u32 *)h->repr;
  u32 *trc = (u32 *)h->tarjan_reach; u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *units = (u32 *)h->shrink_stk;
  u64 scc_top = h->tmp_cnt;
  u64 k = scc_top;
  u32 min_lit = lit;
  while (k > 0ULL) {
    k = k - 1ULL; u32 x = scc[k];
    if (x < min_lit) { min_lit = x; }
    if (x == lit) { break; }
  }
  bool failed = (mark_root == 0xFFFFFFFFu);
  u64 j = k;
  while (j < scc_top) {
    u32 other = scc[j]; repr[other] = min_lit; trc[other] = 0xFFFFFFFFu;
    u32 ro = repr[other ^ 1u];
    if (ro == min_lit) {
      if (h->res_sz < h->max_vars) { units[h->res_sz] = min_lit; h->res_sz = h->res_sz + 1ULL; }
      h->inconsistent = 1ULL; break;
    }
    if (ro != 0xFFFFFFFFu && !failed && mark_root <= tmk[other ^ 1u]) {
      if (h->res_sz < h->max_vars) {
        units[h->res_sz] = root_lit ^ 1u; h->res_sz = h->res_sz + 1ULL;
      }
      failed = true;
    }
    j = j + 1ULL;
  }
  h->tmp_cnt = k;
  return failed;
}

u64 kissat_determine_representatives(FullHdr *h) {
  u64 nlits = h->cur_vars << 1;
  u32 *repr = (u32 *)h->repr; u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *trc = (u32 *)h->tarjan_reach; u32 *scc = (u32 *)h->work_stk1;
  u32 *dv = (u32 *)h->work_stk2; u32 *dpos = (u32 *)h->wsort;
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *fl = (u32 *)h->flags;
  u64 i = 0ULL;
  while (i < nlits) { repr[i] = 0xFFFFFFFFu; tmk[i] = 0u; trc[i] = 0u; i = i + 1ULL; }
  u32 reached = 0u; h->tmp_cnt = 0ULL; h->res_sz = 0ULL;
  u64 s_ticks = 0ULL;
  u64 root = 0ULL;
  while (root < nlits && h->inconsistent == 0ULL) {
    if (tmk[root] == 0u && (fl[root >> 1] & FL_ACTIVE) != 0u) {
      bool failed = false; u32 mroot = reached + 1u;
      u64 dsp = 1ULL; dv[0] = (u32)root; dpos[0] = 0u;
      reached = reached + 1u; tmk[root] = reached; trc[root] = reached;
      scc[h->tmp_cnt] = (u32)root; h->tmp_cnt = h->tmp_cnt + 1ULL;
      while (dsp > 0ULL && h->inconsistent == 0ULL) {
        u32 lit = dv[dsp - 1ULL]; u32 nl = lit ^ 1u; u32 pos = dpos[dsp - 1ULL];
        u64 off = (u64)wvec[(u64)nl << 1]; u32 sz = wvec[((u64)nl << 1) + 1ULL];
        if (pos == 0u) {
          s_ticks = s_ticks + 1ULL + ((sz != 0u) ? (((u64)sz + 31ULL) >> 5) : 0ULL);
        }
        if (pos < sz) {
          u32 w0 = wstk[off + (u64)pos];
          if ((w0 & PW_BIN_FLAG) == 0u) { dpos[dsp - 1ULL] = pos + 2u; continue; }
          dpos[dsp - 1ULL] = pos + 1u;
          u32 ot = w0 & PW_LIT_MASK;
          if ((u64)ot < nlits && (fl[ot >> 1] & FL_ACTIVE) != 0u) {
            if (tmk[ot] == 0u) {
              reached = reached + 1u; tmk[ot] = reached; trc[ot] = reached;
              scc[h->tmp_cnt] = ot; h->tmp_cnt = h->tmp_cnt + 1ULL;
              dv[dsp] = ot; dpos[dsp] = 0u; dsp = dsp + 1ULL;
            } else if (trc[ot] < trc[lit]) {
              trc[lit] = trc[ot];
            }
          }
          continue;
        }
        u32 rlit = trc[lit];
        s_ticks = s_ticks + 1ULL + ((sz != 0u) ? (((u64)sz + 31ULL) >> 5) : 0ULL);
        dsp = dsp - 1ULL;
        if (rlit != tmk[lit]) {
          trc[lit] = rlit;
          if (dsp > 0ULL) {
            u32 par = dv[dsp - 1ULL];
            if (rlit < trc[par]) { trc[par] = rlit; }
          }
        } else {
          u32 mr = failed ? 0xFFFFFFFFu : mroot;
          if (kissat_tarjan_pop_scc(h, (u32)root, lit, mr)) { failed = true; }
        }
      }
    }
    root = root + 1ULL;
  }
  i = 0ULL;
  while (i < nlits) {
    if (repr[i] == 0xFFFFFFFFu) { repr[i] = (u32)i; }
    tmk[i] = 0u; trc[i] = 0u; i = i + 1ULL;
  }
  h->ant_sz = s_ticks;
  return h->res_sz;
}

bool kissat_substitute_eliminate_vars(FullHdr *h, u64 ucnt) {
  u32 *repr = (u32 *)h->repr; u32 *fl = (u32 *)h->flags;
  u64 cv = h->cur_vars;
  // -- intentional deviation: (D6) sentinel ucnt == ~0ULL defers deactivate w/o ABI change.
  if (ucnt == 0xFFFFFFFFFFFFFFFFULL) {
    u64 v = 0ULL;
    while (v < cv) {
      if ((fl[v] & FL_ACTIVE) != 0u) {
        u32 lit = (u32)(v << 1); u32 rep = repr[lit];
        if (rep != lit) {
          if (h->extend_len + 4ULL <= h->extend_cap) {
            kissat_weaken_binary(h, lit ^ 1u, rep);
            kissat_weaken_binary(h, lit, rep ^ 1u);
            kissat_deactivate_variable(h, (u32)v, FL_SUBST);
            h->subst_cnt = h->subst_cnt + 1ULL;
          } else {
            repr[lit] = lit; repr[lit ^ 1u] = lit ^ 1u;
          }
        }
      }
      v = v + 1ULL;
    }
    return true;
  }
  u32 *units = (u32 *)h->shrink_stk;
  u64 k = 0ULL;
  while (k < ucnt) {
    if (!kissat_assign_unit(h, units[k])) { return false; }
    k = k + 1ULL;
  }
  if (kissat_search_propagate(h) == 1ULL || h->inconsistent != 0ULL) { return false; }
  u64 rem = (h->extend_cap > h->extend_len) ? (h->extend_cap - h->extend_len) : 0ULL;
  u64 eq_cnt = 0ULL; u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & FL_ACTIVE) != 0u) {
      u32 lit = (u32)(v << 1); u32 rep = repr[lit];
      if (rep != lit) {
        if (rem >= 4ULL) {
          rem = rem - 4ULL; eq_cnt = eq_cnt + 1ULL;
        } else {
          repr[lit] = lit; repr[lit ^ 1u] = lit ^ 1u;
        }
      }
    }
    v = v + 1ULL;
  }
  h->res_sz = eq_cnt;
  return true;
}

bool kissat_substitute_binaries(FullHdr *h) {
  if (h->oom != 0ULL) { return true; }
  u64 nlits = h->cur_vars << 1;
  u32 *repr = (u32 *)h->repr;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u8 *lm = (u8 *)h->lit_mark;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *lvl = (u32 *)h->level;
  u64 cv = h->cur_vars;
  u32 *dbuf = (u32 *)h->scratch_buf;
  u64 dcap = h->scratch_cap;
  u32 *ustk = (u32 *)h->shrink_stk;
  // -- local bugfix: (V2 WP-1) shrink_stk capacity is max_vars u32s (<< 1 caused OOB write).
  u64 ucap = h->max_vars;
  u64 un = 0ULL;
  u64 zi = 0ULL;
  while (zi < nlits) { lm[zi] = (u8)0; zi = zi + 1ULL; }
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) {
      wvec[l << 1] = 0u;
      l = l + 1ULL;
      continue;
    }
    u32 rl = repr[l];
    u64 dn = 0ULL;
    bool ovf = false;
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      p = p + 1ULL;
      if ((w0 & PW_BIN_FLAG) == 0u) {
        if (p < end) { p = p + 1ULL; }
        continue;
      }
      u32 ot = w0 & PW_LIT_MASK;
      u32 rot = ((u64)ot < nlits) ? repr[ot] : ot;
      if ((u64)rot >= nlits || rot == (rl ^ 1u)) {
        if (l < (u64)ot) {
          if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
          if ((l >> 1) < cv && (vals[l] == (i8)0 || lvl[l >> 1] != 0u)) {
            fl[l >> 1] = fl[l >> 1] | FL_ELIM_C;
          }
          if (((u64)ot >> 1) < cv && (vals[ot] == (i8)0 || lvl[ot >> 1] != 0u)) {
            fl[ot >> 1] = fl[ot >> 1] | FL_ELIM_C;
          }
        }
      } else if (rot == rl) {
        if (l < (u64)ot) {
          if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
          if ((l >> 1) < cv && (vals[l] == (i8)0 || lvl[l >> 1] != 0u)) {
            fl[l >> 1] = fl[l >> 1] | FL_ELIM_C;
          }
          if (((u64)ot >> 1) < cv && (vals[ot] == (i8)0 || lvl[ot >> 1] != 0u)) {
            fl[ot >> 1] = fl[ot >> 1] | FL_ELIM_C;
          }
        }
        if ((u64)rl < nlits && lm[rl] == (u8)0 && un < ucap) {
          lm[rl] = (u8)1;
          ustk[un] = rl;
          un = un + 1ULL;
        }
      } else {
        u32 dst = (rot & PW_LIT_MASK) | PW_BIN_FLAG;
        if (rl == (u32)l) {
          wstk[q] = dst;
          q = q + 1ULL;
        } else {
          if (dn < dcap) { dbuf[dn] = dst; dn = dn + 1ULL; }
          else { ovf = true; }
        }
      }
    }
    u64 c = q;
    while (c < end) { wstk[c] = 0xFFFFFFFFu; c = c + 1ULL; }
    if (q == off) {
      wvec[l << 1] = 0u;
      wvec[(l << 1) + 1ULL] = 0u;
    } else {
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
    }
    h->wusable = h->wusable + (end - q);
    if (ovf) {
      u64 k = 0ULL;
      while (k < un) { lm[ustk[k]] = (u8)0; k = k + 1ULL; }
      h->oom = 1ULL;
      return true;
    }
    c = 0ULL;
    while (c < dn) {
      if (!kissat_push_watch(h, rl, dbuf[c], 0u, 1u)) {
        u64 k = 0ULL;
        while (k < un) { lm[ustk[k]] = (u8)0; k = k + 1ULL; }
        h->oom = 1ULL;
        return true;
      }
      wvec = (u32 *)h->watch_vec;
      wstk = (u32 *)h->watch_stk;
      c = c + 1ULL;
    }
    l = l + 1ULL;
  }
  u64 k = 0ULL;
  while (k < un) { lm[ustk[k]] = (u8)0; k = k + 1ULL; }
  if ((h->wlen > 262144ULL || h->wlen * 4ULL >= h->wcap * 3ULL) &&
      h->wusable * 4ULL >= h->wlen * 3ULL) {
    kissat_defrag_vectors(h);
  }
  k = 0ULL;
  while (k < un) {
    u32 u = ustk[k];
    if (vals[u] < (i8)0) { h->inconsistent = 1ULL; return false; }
    if (vals[u] == (i8)0 && !kissat_assign_unit(h, u)) { return false; }
    k = k + 1ULL;
  }
  if (h->propagated < h->trail_end && kissat_search_propagate(h) == 1ULL) {
    return false;
  }
  return h->inconsistent == 0ULL;
}

bool kissat_substitute_clauses(FullHdr *h) {
  if (h->oom != 0ULL) { return true; }
  u32 *ar = (u32 *)h->arena; u32 *repr = (u32 *)h->repr;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags; u32 *lvl = (u32 *)h->level;
  u64 cv = h->cur_vars;
  u32 *orig = (u32 *)h->scratch_buf; u64 orig_cap = h->scratch_cap;
  u8 *lm = (u8 *)h->lit_mark; u64 nlits = h->cur_vars << 1;
  u32 *ustk = (u32 *)h->work_stk1; u64 ucap = h->max_vars << 1;
  u32 *tmk = (u32 *)h->tarjan_mark;
  u64 un = 0ULL;
  u64 p = 0ULL;
  while (p < h->arena_len) {
    u32 hdr = ar[p]; u32 sz = ar[p + 2ULL]; u64 np = (u64)kissat_arena_next(h, (u32)p);
    if ((hdr & PH_GARB) != 0u || sz < 3u) { p = np; continue; }
    bool chg = false; u32 k = 0u;
    while (k < sz) {
      u32 l = ar[p + 3ULL + (u64)k];
      if ((u64)l < nlits && (repr[l] != l || vals[l] != (i8)0)) { chg = true; break; }
      k = k + 1u;
    }
    if (!chg) { p = np; continue; }
    bool saved = ((hdr & PH_RED) == 0u && (u64)sz <= orig_cap);
    if (saved) {
      k = 0u;
      while (k < sz) { orig[k] = ar[p + 3ULL + (u64)k]; k = k + 1u; }
    }
    bool taut = false; u32 nsz = 0u; k = 0u;
    while (k < sz) {
      u32 rl = repr[ar[p + 3ULL + (u64)k]];
      i8 rv = vals[rl];
      if (rv > (i8)0 || lm[rl ^ 1u] != (u8)0) { taut = true; break; }
      if (rv == (i8)0 && lm[rl] == (u8)0) {
        lm[rl] = (u8)1; ar[p + 3ULL + (u64)nsz] = rl; nsz = nsz + 1u;
      }
      k = k + 1u;
    }
    k = 0u; while (k < nsz) { lm[ar[p + 3ULL + (u64)k]] = (u8)0; k = k + 1u; }
    if (taut || nsz <= 2u) {
      if ((hdr & PH_RED) == 0u) {
        u32 oi = 0u;
        while (oi < sz) {
          u32 ol = saved ? orig[oi] : ar[p + 3ULL + (u64)oi];
          u32 ov = ol >> 1;
          if ((u64)ov < cv && (vals[ol] == (i8)0 || lvl[ov] != 0u)) {
            fl[ov] = fl[ov] | FL_ELIM_C;
          }
          oi = oi + 1u;
        }
      }
      ar[p] = hdr | PH_GARB; h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      if ((hdr & PH_RED) != 0u) {
        if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
      } else {
        if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
      }
      if (!taut && nsz == 0u) {
        u64 zk = 0ULL; while (zk < un) { tmk[ustk[zk] >> 1] = 0u; zk = zk + 1ULL; }
        h->inconsistent = 1ULL; return false;
      }
      if (!taut && nsz == 1u) {
        u32 ul = ar[p + 3ULL];
        u32 bit = ((ul & 1u) != 0u) ? 2u : 1u;
        if ((u64)(ul >> 1) < h->max_vars && (tmk[ul >> 1] & bit) == 0u && un < ucap) {
          tmk[ul >> 1] = tmk[ul >> 1] | bit;
          ustk[un] = ul;
          un = un + 1ULL;
        }
      }
      if (!taut && nsz == 2u) {
        u64 br = kissat_new_binary_clause_raw(h, ar[p + 3ULL], ar[p + 4ULL]);
        if (br == 20ULL) { return false; }
        if (br == 2ULL || h->oom != 0ULL) { h->oom = 1ULL; return true; }
      }
    } else if (nsz < sz) {
      ar[p + 2ULL] = nsz; ar[p + 1ULL] = 2u;
      if ((hdr & PH_SHRK) == 0u) {
        ar[p] = hdr | PH_SHRK; ar[p + 3ULL + (u64)sz - 1ULL] = 0xFFFFFFFFu;
      }
    }
    p = np;
  }
  u64 k = 0ULL;
  while (k < un) { tmk[ustk[k] >> 1] = 0u; k = k + 1ULL; }
  k = 0ULL;
  while (k < un) {
    u32 ul = ustk[k];
    if (vals[ul] < (i8)0) { h->inconsistent = 1ULL; return false; }
    if (vals[ul] == (i8)0 && !kissat_assign_unit(h, ul)) { return false; }
    k = k + 1ULL;
  }
  if (h->propagated < h->trail_end && kissat_search_propagate(h) == 1ULL) {
    return false;
  }
  return h->inconsistent == 0ULL;
}

u64 kissat_substitute(FullHdr *h) {
  kissat_set_watermark4(h, kissat_get_watermark4(h) & (~0x40000ULL));
  u32 *gu_su = (u32 *)h->glue_used;
  bool complete = (gu_su[34] != 0u);
  gu_su[34] = 0u;
  if (h->cur_level != 0ULL) { kissat_backtrack(h, 0ULL); }
  if (h->oom != 0ULL) { return 1ULL; }
  u64 last_p = kissat_get_watermark(h, M6_WM_PROBE_TICKS);
  u64 dticks = (h->search_ticks > last_p) ? (h->search_ticks - last_p) : 0ULL;
  u64 sub_lim = f64u_to_u64(f64u_mul(0x3F847AE147AE147BULL, f64u_from_u64(dticks)));
  bool did_strip = false;
  u64 round = 0ULL;
  while (round < 2ULL && h->inconsistent == 0ULL && h->oom == 0ULL) {
    u64 before = h->subst_cnt;
    u64 before_unass = h->unassigned;
    u64 ucnt = kissat_determine_representatives(h);
    u64 r_ticks = h->ant_sz;
    if (h->inconsistent != 0ULL) { return 20ULL; }
    if (!kissat_substitute_eliminate_vars(h, ucnt)) { return 20ULL; }
    bool any_sub = (ucnt > 0ULL || h->res_sz > 0ULL);
    if (round > 0ULL && !any_sub) { break; }
    if (round == 0ULL || any_sub) {
      if (!kissat_substitute_binaries(h)) { return 20ULL; }
      did_strip = true;
    }
    if (h->oom != 0ULL) { break; }
    if (!kissat_substitute_clauses(h)) { return 20ULL; }
    if (h->oom != 0ULL) { break; }
    if (!kissat_substitute_eliminate_vars(h, 0xFFFFFFFFFFFFFFFFULL)) { return 20ULL; }
    if (h->subst_cnt == before && h->unassigned == before_unass) { break; }
    round = round + 1ULL;
    if (!complete && r_ticks > sub_lim) { break; }
  }
  if (did_strip && h->inconsistent == 0ULL && h->oom == 0ULL) {
    kissat_watch_large_clauses(h);
    if (h->oom != 0ULL) { return 1ULL; }
    kissat_set_watermark4(h, kissat_get_watermark4(h) | 0x40000ULL);
    // -- local bugfix: (ablate) reset propagated = 0ULL after rewatching stripped units.
    h->propagated = 0ULL;
    if (kissat_search_propagate(h) == 1ULL) { return 20ULL; }
  }
  if (h->inconsistent == 0ULL && h->oom == 0ULL &&
      h->cur_level == 0ULL && h->unflushed > 0ULL) {
    if (kissat_flush_trail(h) != 1ULL) {
      return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
    }
  }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Substitute
