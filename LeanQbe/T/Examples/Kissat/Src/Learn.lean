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
# Kissat C0 Learned Clause Emission, Eager Subsumption & OOM Recovery (`Src/Learn.lean`)

Mirrors upstream `kissat/src/learn.c` (`4` live functions, DAG level `L4`):
- `kissat_determine_new_level` (R4: `kissat_determine_new_level`)
- `kissat_one_literal_on_conflict_level` (R4: `kissat_one_literal_on_conflict_level`)
- `kissat_eagerly_subsume_last_learned` (R4: `kissat_eagerly_subsume_last_learned`)
- `kissat_learn_clause` (R4: `kissat_learn_clause`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Learn

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! learn "
#include \"kissat_internal.h\"

extern void kissat_backtrack_after_conflict(FullHdr *h, u64 target_lvl);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_unwatch_large(FullHdr *h, u32 lit, u32 cref);
extern u64 kissat_reduce(FullHdr *h, bool force);
extern u64 kissat_new_clause(FullHdr *h, u32 len, u32 glue, bool red);
extern u64 kissat_reduce_purge(FullHdr *h);

u64 kissat_determine_new_level(FullHdr *h, u64 jump) {
  if (h->cur_level == 0ULL) { return 0ULL; }
  u64 back = h->cur_level - 1ULL;
  if (jump >= back) { return jump; }
  if (back - jump > h->chrono_levels) { return back; }
  return jump;
}

u64 kissat_one_literal_on_conflict_level(FullHdr *h) {
  u32 *lvl = (u32 *)h->level;
  u32 *ar = (u32 *)h->arena;
  if (h->confl_type == 1ULL) {
    u32 a = (u32)h->confl_lit0; u32 b = (u32)h->confl_lit1;
    u32 la = lvl[a >> 1]; u32 lb = lvl[b >> 1];
    u64 clvl = (la >= lb) ? (u64)la : (u64)lb;
    if (clvl == 0ULL) { return 20ULL; }
    if (clvl < h->cur_level) { kissat_backtrack_after_conflict(h, clvl); }
    if (la == lb) { return 0ULL; }
    u32 forced = (la > lb) ? a : b;
    u32 other = (la > lb) ? b : a;
    u64 jlvl = (la > lb) ? (u64)lb : (u64)la;
    u64 nlvl = kissat_determine_new_level(h, jlvl);
    kissat_backtrack_after_conflict(h, nlvl);
    u32 jr_ol = (other & PW_LIT_MASK) | PW_BIN_FLAG;
    if (jlvl > 0ULL) {
      u32 *rsns_ol = (u32 *)h->reason;
      u32 nr_ol = rsns_ol[other >> 1];
      if (nr_ol != 0xFFFFFFFFu && (nr_ol & PW_BIN_FLAG) != 0u) { jr_ol = nr_ol; }
    }
    kissat_assign_at_level(h, forced, jr_ol, (u32)jlvl);
    return 1ULL;
  }
  u32 cref = (u32)h->confl_ref;
  if ((u64)cref + 3ULL > h->arena_len) { return 2ULL; }
  u32 csz = ar[(u64)cref + 2ULL];
  u64 clvl = 0ULL; u64 jlvl = 0ULL; u64 cnt = 0ULL; u32 forced = 0xFFFFFFFFu;
  u32 i = 0u;
  while (i < csz) {
    u32 l = ar[(u64)cref + 3ULL + (u64)i]; u64 ll = (u64)lvl[l >> 1];
    if (cnt == 0ULL || ll > clvl) {
      jlvl = (cnt == 0ULL) ? 0ULL : clvl; clvl = ll; cnt = 1ULL; forced = l;
    } else if (ll == clvl) {
      if (clvl > jlvl) { jlvl = ll; } cnt = cnt + 1ULL;
    } else if (ll > jlvl) { jlvl = ll; }
    i = i + 1u;
  }
  if (clvl == 0ULL) { return 20ULL; }
  if (clvl < h->cur_level) { kissat_backtrack_after_conflict(h, clvl); }
  u32 pos = 0u;
  while (pos < 2u) {
    u32 lit = ar[(u64)cref + 3ULL + (u64)pos];
    u32 hl = lvl[lit >> 1];
    u32 hp = pos;
    u32 j = pos + 1u;
    while (j < csz) {
      u32 cand = ar[(u64)cref + 3ULL + (u64)j];
      u32 cl = lvl[cand >> 1];
      if (cl > hl) { hl = cl; hp = j; }
      j = j + 1u;
    }
    if (hp != pos) {
      u32 high_lit = ar[(u64)cref + 3ULL + (u64)hp];
      if (hp > 1u) {
        u32 other = ar[(u64)cref + 3ULL + (u64)(pos ^ 1u)];
        if (h->wcap - h->wlen < 2ULL) {
          if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
          if (h->wcap - h->wlen < 2ULL) { h->oom = 1ULL; return 2ULL; }
        }
        if (!kissat_push_watch(h, high_lit, other & PW_LIT_MASK, cref, 2u)) {
          h->oom = 1ULL; return 2ULL;
        }
        ar[(u64)cref + 3ULL + (u64)pos] = high_lit;
        ar[(u64)cref + 3ULL + (u64)hp] = lit;
        kissat_unwatch_large(h, lit, cref);
      } else {
        ar[(u64)cref + 3ULL + (u64)pos] = high_lit;
        ar[(u64)cref + 3ULL + (u64)hp] = lit;
      }
    }
    pos = pos + 1u;
  }
  if (cnt > 1ULL) { return 0ULL; }
  u64 nlvl = kissat_determine_new_level(h, jlvl);
  kissat_backtrack_after_conflict(h, nlvl);
  kissat_assign_at_level(h, forced, cref, (u32)jlvl);
  return 1ULL;
}

void kissat_eagerly_subsume_last_learned(FullHdr *h, u64 new_ref) {
  u8 *lm = (u8 *)h->lit_mark;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *ar = (u32 *)h->arena;
  u32 *ll = (u32 *)h->last_learned;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason;
  u64 tlen = h->tmp_len;
  u64 i = 0ULL;
  while (i < tlen) { lm[tmp[i]] = (u8)1; i = i + 1ULL; }
  bool subsumed = false;
  i = 0ULL;
  while (i < 4ULL) {
    u32 cr = ll[i];
    if (cr != 0xFFFFFFFFu && (u64)cr + 3ULL <= h->arena_len) {
      u32 hdr = ar[cr]; u32 csz = ar[(u64)cr + 2ULL];
      if ((hdr & PH_GARB) == 0u && (hdr & PH_RED) != 0u && (u64)csz > tlen &&
          (u64)cr + 3ULL + (u64)csz <= h->arena_len) {
        u64 need = tlen; u64 rem = (u64)csz; u32 j = 0u;
        while (j < csz) {
          if (lm[ar[(u64)cr + 3ULL + (u64)j]] != (u8)0) {
            need = need - 1ULL; if (need == 0ULL) { break; }
          } else { rem = rem - 1ULL; if (rem < need) { break; } }
          j = j + 1u;
        }
        if (need == 0ULL) {
          bool act = false; u32 rj = 0u;
          while (rj < csz) {
            u32 rl = ar[(u64)cr + 3ULL + (u64)rj];
            if ((u64)rl < (h->cur_vars << 1) && vals[rl] > (i8)0 &&
                lvl[rl >> 1] > 0u && rsns[rl >> 1] == cr) { act = true; break; }
            rj = rj + 1u;
          }
          if (!act) {
            ar[cr] = hdr | PH_GARB;
            h->arena_garbage = h->arena_garbage + 3ULL + (u64)csz;
            if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
            ll[i] = 0xFFFFFFFFu;
            h->eager_sub_cnt = h->eager_sub_cnt + 1ULL;
            subsumed = true;
          }
        }
      }
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < tlen) { lm[tmp[i]] = (u8)0; i = i + 1ULL; }
  if (subsumed) {
    u64 q = 0ULL; u64 p = 0ULL;
    while (p < 4ULL) {
      u32 cr = ll[p];
      if (cr != 0xFFFFFFFFu) { ll[q] = cr; q = q + 1ULL; }
      p = p + 1ULL;
    }
    while (q < 4ULL) { ll[q] = 0xFFFFFFFFu; q = q + 1ULL; }
  }
  if (new_ref < 0x80000000ULL) {
    u64 k = 3ULL;
    while (k > 0ULL) { ll[k] = ll[k - 1ULL]; k = k - 1ULL; }
    ll[0] = (u32)new_ref;
  }
}

u64 kissat_learn_clause(FullHdr *h, u64 glue) {
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *lvl = (u32 *)h->level;
  i8 *vals = (i8 *)h->values;
  u32 uip_lit = tmp[0];
  if (h->tmp_len == 1ULL) {
    u64 nlvl_u = kissat_determine_new_level(h, 0ULL);
    kissat_backtrack_after_conflict(h, nlvl_u);
    if (vals[uip_lit] != (i8)0) { return 0ULL; }
    kissat_assign_at_level(h, uip_lit, 0xFFFFFFFFu, 0u);
    if (h->probing == 0ULL) { h->iterating = 1ULL; }
    kissat_eagerly_subsume_last_learned(h, 0xFFFFFFFFULL);
    return 1ULL;
  }
  u64 tlen = h->tmp_len;
  u64 back = h->cur_level - 1ULL;
  u64 q = 1ULL;
  u32 jump_lit = tmp[1];
  u64 max_lvl = (u64)lvl[((u64)jump_lit) >> 1];
  if (max_lvl < back) {
    u64 i = 2ULL;
    while (i < tlen) {
      u32 x = tmp[i];
      u64 lx = (u64)lvl[((u64)x) >> 1];
      if (lx > max_lvl) {
        max_lvl = lx;
        jump_lit = x;
        q = i;
        if (lx >= back) { break; }
      }
      i = i + 1ULL;
    }
    if (q != 1ULL) {
      tmp[q] = tmp[1];
      tmp[1] = jump_lit;
    }
  }
  if (max_lvl >= h->cur_level) { max_lvl = back; }
  u64 nlvl = kissat_determine_new_level(h, max_lvl);
  kissat_backtrack_after_conflict(h, nlvl);
  if (h->arena_len + h->tmp_len + 8ULL > h->arena_cap || h->wcap - h->wlen < 32ULL) {
    if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
    if (h->arena_len + h->tmp_len + 8ULL > h->arena_cap) {
      u64 rr = kissat_reduce(h, true);
      if (rr == 20ULL) { return 20ULL; }
      if (rr != 1ULL) { return 0ULL; }
      if (h->cur_level != nlvl || vals[uip_lit] != (i8)0) { return 1ULL; }
    }
  }
  u64 new_ref = kissat_new_clause(h, (u32)h->tmp_len, (u32)glue, true);
  u64 step = 0ULL;
  while (new_ref == 0xFFFFFFFFULL && step < 3ULL) {
    if (step == 0ULL) {
      if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
    } else {
      u64 gr = (step == 1ULL) ? kissat_reduce(h, true) : kissat_reduce_purge(h);
      if (gr == 20ULL) { return 20ULL; }
      if (gr != 1ULL) { return 0ULL; }
      if (h->cur_level != nlvl || vals[uip_lit] != (i8)0) { return 1ULL; }
    }
    new_ref = kissat_new_clause(h, (u32)h->tmp_len, (u32)glue, true);
    step = step + 1ULL;
  }
  if (new_ref == 0xFFFFFFFFULL) { h->oom = 1ULL; return 0ULL; }
  if (vals[uip_lit] != (i8)0) { return 0ULL; }
  if (new_ref != 0xFFFFFFFEULL && new_ref < h->arena_len) {
    u32 *ar = (u32 *)h->arena;
    ar[new_ref] = ar[new_ref] | (31u << 27);
  }
  u32 rsn = (u32)new_ref;
  if (new_ref == 0xFFFFFFFEULL) {
    rsn = (tmp[1] & PW_LIT_MASK) | PW_BIN_FLAG;
    if (max_lvl > 0ULL) {
      u32 *rsns_lc = (u32 *)h->reason;
      u32 nr_lc = rsns_lc[tmp[1] >> 1];
      if (nr_lc != 0xFFFFFFFFu && (nr_lc & PW_BIN_FLAG) != 0u) { rsn = nr_lc; }
    }
  }
  kissat_assign_at_level(h, uip_lit, rsn, (u32)max_lvl);
  kissat_eagerly_subsume_last_learned(h, new_ref);
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Learn
