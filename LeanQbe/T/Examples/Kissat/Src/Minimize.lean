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
# Kissat C0 Recursive Clause Minimization & Block Shrinking (`Src/Minimize.lean`)

Mirrors upstream `kissat/src/minimize.c, shrink.c` (`6` live functions, DAG level `L0`):
- `kissat_minimize_mark` (R4: `kissat_minimize_mark`)
- `kissat_sort_deduced_clause` (R4: `kissat_sort_deduced_clause`)
- `kissat_minimize_literal` (R4: `kissat_minimize_literal`)
- `kissat_shrink_lower_literal` (R4: `kissat_shrink_lower_literal`)
- `kissat_shrink_block` (R4: `kissat_shrink_block`)
- `kissat_shrink_and_minimize_impl` (R4: `kissat_shrink_and_minimize_impl`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Minimize

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! minimize "#include \"kissat_internal.h\"

void kissat_minimize_mark(FullHdr *h, u32 v, u8 tag) {
  u64 cv = h->cur_vars;
  if ((u64)v >= cv) { return; }
  u8 *mrk = (u8 *)h->mark;
  if ((mrk[v] & tag) != (u8)0) { return; }
  if (mrk[v] == (u8)0) {
    if (h->min_clr_len < cv) {
      u32 *mclr = (u32 *)h->min_clr;
      mclr[h->min_clr_len] = v;
      h->min_clr_len = h->min_clr_len + 1ULL;
    } else { h->min_clr_full = 1ULL; }
  }
  mrk[v] = mrk[v] | tag;
}

void kissat_sort_deduced_clause(FullHdr *h) {
  u64 tlen = h->tmp_len;
  u64 mv = h->max_vars;
  if (tlen <= 2ULL || tlen > mv) {
    return;
  }
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *lvl = (u32 *)h->level;
  if (tlen <= 32ULL) {
    u64 *sh64 = (u64 *)h->wsort;
    u64 k = 1ULL;
    while (k < tlen) {
      u32 x = tmp[k];
      u32 lx = lvl[((u64)x) >> 1];
      sh64[k] = ((u64)lx << 32) | (u64)x;
      k = k + 1ULL;
    }
    u64 i = 2ULL;
    while (i < tlen) {
      u64 x64 = sh64[i];
      u64 kx = x64 >> 32;
      u64 j = i;
      while (j > 1ULL && (sh64[j - 1ULL] >> 32) > kx) {
        sh64[j] = sh64[j - 1ULL];
        j = j - 1ULL;
      }
      sh64[j] = x64;
      i = i + 1ULL;
    }
    k = 1ULL;
    while (k < tlen) {
      tmp[k] = (u32)sh64[k];
      k = k + 1ULL;
    }
    return;
  }
  u32 *sh = (u32 *)h->wsort;
  u32 x1 = tmp[1];
  sh[1] = x1;
  u32 l1 = lvl[((u64)x1) >> 1];
  u32 min_l = l1;
  u32 max_l = l1;
  u64 k = 2ULL;
  while (k < tlen) {
    u32 x = tmp[k];
    sh[k] = x;
    u32 lx = lvl[((u64)x) >> 1];
    if (lx < min_l) { min_l = lx; }
    if (lx > max_l) { max_l = lx; }
    k = k + 1ULL;
  }
  u64 span = (u64)max_l - (u64)min_l + 1ULL;
  u64 n = tlen - 1ULL;
  if (span == 1ULL) {
    return;
  }
  if (span <= mv && span <= (n << 2)) {
    u64 b = 0ULL;
    while (b < span) {
      sh[mv + b] = 0u;
      b = b + 1ULL;
    }
    k = 1ULL;
    while (k < tlen) {
      u32 x = sh[k];
      u64 bi = (u64)lvl[((u64)x) >> 1] - (u64)min_l;
      sh[mv + bi] = sh[mv + bi] + 1u;
      k = k + 1ULL;
    }
    u64 pos = 1ULL;
    b = 0ULL;
    while (b < span) {
      u32 c = sh[mv + b];
      sh[mv + b] = (u32)pos;
      pos = pos + (u64)c;
      b = b + 1ULL;
    }
    k = 1ULL;
    while (k < tlen) {
      u32 x = sh[k];
      u64 bi = (u64)lvl[((u64)x) >> 1] - (u64)min_l;
      u64 dst = (u64)sh[mv + bi];
      sh[mv + bi] = (u32)(dst + 1ULL);
      tmp[dst] = x;
      k = k + 1ULL;
    }
    return;
  }
  u64 w = 1ULL;
  while (w < n) {
    u64 lo = 1ULL;
    while (lo < tlen) {
      u64 mid = (lo + w < tlen) ? (lo + w) : tlen;
      u64 hi = (lo + (w << 1) < tlen) ? (lo + (w << 1)) : tlen;
      u64 i0 = lo;
      u64 i1 = mid;
      u64 dst = lo;
      while (i0 < mid && i1 < hi) {
        if (lvl[((u64)tmp[i0]) >> 1] <= lvl[((u64)tmp[i1]) >> 1]) {
          sh[dst] = tmp[i0]; i0 = i0 + 1ULL;
        } else {
          sh[dst] = tmp[i1]; i1 = i1 + 1ULL;
        }
        dst = dst + 1ULL;
      }
      while (i0 < mid) { sh[dst] = tmp[i0]; i0 = i0 + 1ULL; dst = dst + 1ULL; }
      while (i1 < hi) { sh[dst] = tmp[i1]; i1 = i1 + 1ULL; dst = dst + 1ULL; }
      u64 cp = lo;
      while (cp < hi) { tmp[cp] = sh[cp]; cp = cp + 1ULL; }
      lo = hi;
    }
    w = w << 1;
  }
}

bool kissat_minimize_literal(FullHdr *h, u32 root_lit, bool minimizing, bool lit_in_clause) {
  u64 cv = h->cur_vars;
  u32 root_v = root_lit >> 1;
  if ((u64)root_v >= cv || h->min_depth == 0ULL) { return false; }
  u32 *rsns = (u32 *)h->reason;
  if (rsns[root_v] == 0xFFFFFFFFu) { return false; }
  u8 *mrk = (u8 *)h->mark; u32 *lvl = (u32 *)h->level;
  u32 *ar = (u32 *)h->arena; u32 *stk = (u32 *)h->wsort;
  u32 *used = (u32 *)h->work_stk2;
  u64 cur_depth = lit_in_clause ? 0ULL : 1ULL;
  if (cur_depth >= h->min_depth) { return false; }
  u32 rlvl = lvl[root_v];
  if ((minimizing || cur_depth == 0ULL) && (u64)rlvl < h->max_vars &&
      (u64)rlvl < h->cur_level && used[rlvl] <= 1u) {
    return false;
  }
  u64 mv = h->max_vars;
  u64 alen = h->arena_len;
  u64 clvl = h->cur_level;
  u64 mdepth = h->min_depth;
  u64 is_prob = h->probing;
  stk[0] = root_v; stk[1] = 0u;
  u64 sp = 0ULL; bool ok = false; u64 steps = 0ULL;
  u64 max_steps = (alen + cv) * 4ULL + 64ULL;
  while (steps < max_steps) {
    steps = steps + 1ULL;
    u32 v = stk[sp << 1]; u32 pword = stk[(sp << 1) + 1ULL];
    u32 pos = pword & 0x7FFFFFFFu;
    if ((u64)v >= cv) { break; }
    u32 rsn = rsns[v];
    if (rsn == 0xFFFFFFFFu) { break; }
    bool is_bin = ((rsn & PW_BIN_FLAG) != 0u);
    if (is_bin) {
      if (pos == 0u) {
        stk[(sp << 1) + 1ULL] = pword | 1u;
        u32 u = (rsn & PW_LIT_MASK) >> 1;
        if ((u64)u >= cv) { break; }
        u32 ul = lvl[u];
        if (u == v || ul == 0u) { continue; }
        u8 mu = mrk[u];
        if ((mu & (u8)2) != (u8)0) { continue; }
        if ((mu & (u8)4) != (u8)0) { break; }
        if (rsns[u] == 0xFFFFFFFFu) { kissat_minimize_mark(h, u, (u8)4); break; }
        if (minimizing && (u64)ul < h->max_vars && (u64)ul < clvl && used[ul] <= 1u) { break; }
        if ((rsns[u] & PW_BIN_FLAG) == 0u) {
          if (cur_depth + 1ULL >= mdepth || sp + 1ULL >= mv) { break; }
          cur_depth = cur_depth + 1ULL;
          sp = sp + 1ULL; stk[sp << 1] = u; stk[(sp << 1) + 1ULL] = 0x80000000u;
          continue;
        }
        if (sp + 1ULL >= mv) { break; }
        sp = sp + 1ULL; stk[sp << 1] = u; stk[(sp << 1) + 1ULL] = 0u;
        continue;
      }
      if (sp == 0ULL) { ok = true; break; }
      kissat_minimize_mark(h, v, (u8)2);
      if ((pword & 0x80000000u) != 0u && cur_depth > 0ULL) { cur_depth = cur_depth - 1ULL; }
      sp = sp - 1ULL;
      continue;
    }
    if ((u64)rsn + 3ULL > alen) { break; }
    u32 sz = ar[(u64)rsn + 2ULL];
    if (sz < 3u || (u64)rsn + 3ULL + (u64)sz > alen) { break; }
    if (pos == 0u && is_prob == 0ULL) { h->search_ticks = h->search_ticks + 1ULL; }
    if (pos < sz) {
      stk[(sp << 1) + 1ULL] = (pword & 0x80000000u) | (pos + 1u);
      u32 l = ar[(u64)rsn + 3ULL + (u64)pos];
      u32 u = l >> 1;
      if ((u64)u >= cv) { break; }
      u32 ul = lvl[u];
      if (u == v || ul == 0u) { continue; }
      u8 mu = mrk[u];
      if ((mu & (u8)2) != (u8)0) { continue; }
      if ((mu & (u8)4) != (u8)0) { break; }
      if (rsns[u] == 0xFFFFFFFFu) { kissat_minimize_mark(h, u, (u8)4); break; }
      if (minimizing && (u64)ul < h->max_vars && (u64)ul < clvl && used[ul] <= 1u) { break; }
      if (cur_depth + 1ULL >= mdepth || sp + 1ULL >= mv) { break; }
      cur_depth = cur_depth + 1ULL;
      sp = sp + 1ULL; stk[sp << 1] = u; stk[(sp << 1) + 1ULL] = 0x80000000u;
      continue;
    }
    if (sp == 0ULL) { ok = true; break; }
    kissat_minimize_mark(h, v, (u8)2);
    if ((pword & 0x80000000u) != 0u && cur_depth > 0ULL) { cur_depth = cur_depth - 1ULL; }
    sp = sp - 1ULL;
  }
  if (!ok) {
    u64 j = 1ULL;
    while (j <= sp) { kissat_minimize_mark(h, stk[j << 1], (u8)4); j = j + 1ULL; }
    return false;
  }
  return true;
}

bool kissat_shrink_lower_literal(FullHdr *h, u32 ot, u32 ov) {
  u8 *mrk = (u8 *)h->mark;
  if ((mrk[ov] & (u8)2) != (u8)0) { return true; }
  if ((mrk[ov] & (u8)4) != (u8)0 || !kissat_minimize_literal(h, ot, false, false)) {
    kissat_minimize_mark(h, ov, (u8)4);
    return false;
  }
  kissat_minimize_mark(h, ov, (u8)2);
  return true;
}

bool kissat_shrink_block(FullHdr *h, u64 beg, u64 end_b, u32 blvl, u64 max_tr) {
  u32 *tmp = (u32 *)h->tmp_lits; u8 *mrk = (u8 *)h->mark;
  u32 *lvl = (u32 *)h->level; u32 *rsns = (u32 *)h->reason;
  u32 *trl = (u32 *)h->trail; u32 *sstk = (u32 *)h->shrink_stk;
  u32 *ar = (u32 *)h->arena; u64 cv = h->cur_vars; u64 alen = h->arena_len;
  u64 open = end_b - beg; u64 slen = 0ULL; u64 k = beg;
  while (k < end_b) {
    u32 v = tmp[k] >> 1; mrk[v] = mrk[v] | (u8)8;
    sstk[slen] = v; slen = slen + 1ULL; k = k + 1ULL;
  }
  bool failed = false; u32 uip = 0xFFFFFFFFu; u64 t = max_tr;
  while (!failed) {
    while (true) {
      if (t >= h->trail_end) { failed = true; break; }
      u32 lit = trl[t];
      if ((mrk[lit >> 1] & (u8)8) != (u8)0) { uip = lit; break; }
      if (t == 0ULL) { failed = true; break; }
      t = t - 1ULL;
    }
    if (failed || open == 1ULL || t == 0ULL) {
      if (open != 1ULL) { failed = true; }
      break;
    }
    t = t - 1ULL;
    u32 rsn = rsns[uip >> 1];
    if (rsn == 0xFFFFFFFFu) { failed = true; break; }
    bool is_bin = ((rsn & PW_BIN_FLAG) != 0u);
    if (is_bin) {
      u32 ot = rsn & PW_LIT_MASK;
      u32 ov = ot >> 1;
      if (ot != uip && (u64)ov < cv) {
        u32 lov = lvl[ov];
        u8 mov = mrk[ov];
        if (lov > 0u && (mov & (u8)8) == (u8)0) {
          if (lov < blvl) {
            if ((mov & (u8)2) == (u8)0) {
              if (!kissat_shrink_lower_literal(h, ot, ov)) { failed = true; }
            }
          } else if (lov == blvl && slen < cv) {
            mrk[ov] = mov | (u8)8; sstk[slen] = ov;
            slen = slen + 1ULL; open = open + 1ULL;
          } else { failed = true; }
        }
      }
    } else {
      if ((u64)rsn + 3ULL > alen) { failed = true; break; }
      u32 csz = ar[(u64)rsn + 2ULL];
      if (csz < 3u || (u64)rsn + 3ULL + (u64)csz > alen) { failed = true; break; }
      // -- local bugfix: (R4 P1-3) guard search_ticks against probing minimize calls.
      if (h->probing == 0ULL) { h->search_ticks = h->search_ticks + 1ULL; }
      u32 i = 0u;
      while (i < csz && !failed) {
        u32 ot = ar[(u64)rsn + 3ULL + (u64)i];
        u32 ov = ot >> 1;
        if (ot != uip && (u64)ov < cv) {
          u32 lov = lvl[ov];
          u8 mov = mrk[ov];
          if (lov > 0u && (mov & (u8)8) == (u8)0) {
            if (lov < blvl) {
              if ((mov & (u8)2) == (u8)0) {
                if (!kissat_shrink_lower_literal(h, ot, ov)) { failed = true; }
              }
            } else if (lov == blvl && slen < cv) {
              mrk[ov] = mov | (u8)8; sstk[slen] = ov;
              slen = slen + 1ULL; open = open + 1ULL;
            } else { failed = true; }
          }
        }
        i = i + 1u;
      }
    }
    if (!failed) { open = open - 1ULL; }
  }
  if (failed || uip == 0xFFFFFFFFu) {
    u64 i = 0ULL;
    while (i < slen) { u32 sv = sstk[i]; mrk[sv] = mrk[sv] & (u8)0xF7; i = i + 1ULL; }
    return false;
  }
  k = beg;
  while (k < end_b) { tmp[k] = 0xFFFFFFFFu; k = k + 1ULL; }
  tmp[beg] = uip ^ 1u;
  u64 i = 0ULL;
  while (i < slen) {
    u32 sv = sstk[i]; mrk[sv] = mrk[sv] & (u8)0xF7;
    kissat_minimize_mark(h, sv, (u8)2); i = i + 1ULL;
  }
  return true;
}

u64 kissat_shrink_and_minimize_impl(FullHdr *h) {
  u64 cv = h->cur_vars; u64 orig_tlen = h->tmp_len;
  if (h->probing == 0ULL) { h->conflicts = h->conflicts + 1ULL; }
  if (orig_tlen <= 1ULL || orig_tlen > cv) {
    h->learned_lits = h->learned_lits + orig_tlen; return 0ULL;
  }
  kissat_sort_deduced_clause(h);
  u32 *tmp = (u32 *)h->tmp_lits; u32 *lvl = (u32 *)h->level; u32 *tpos = (u32 *)h->trail_pos;
  u32 *used = (u32 *)h->work_stk2;
  u64 pre_glue = 0ULL; u32 prev_ul = 0xFFFFFFFFu;
  u64 ui = 1ULL;
  while (ui < orig_tlen) {
    u32 ul_i = lvl[tmp[ui] >> 1];
    if (ul_i != prev_ul) {
      if ((u64)ul_i < h->max_vars) { used[ul_i] = 1u; }
      pre_glue = pre_glue + 1ULL;
      prev_ul = ul_i;
    } else {
      if ((u64)ul_i < h->max_vars) { used[ul_i] = used[ul_i] + 1u; }
    }
    ui = ui + 1ULL;
  }
  h->min_clr_len = 0ULL; h->min_clr_full = 0ULL;
  u64 i = 0ULL;
  while (i < orig_tlen) { kissat_minimize_mark(h, tmp[i] >> 1, (u8)2); i = i + 1ULL; }
  u64 tlen = orig_tlen;
  u64 beg = 1ULL;
  while (beg < tlen) {
    u32 blvl = lvl[tmp[beg] >> 1]; u64 max_tr = (u64)tpos[tmp[beg] >> 1];
    u64 end_b = beg + 1ULL;
    while (end_b < tlen && lvl[tmp[end_b] >> 1] == blvl) {
      u64 tp = (u64)tpos[tmp[end_b] >> 1];
      if (tp > max_tr) { max_tr = tp; }
      end_b = end_b + 1ULL;
    }
    if (end_b - beg >= 2ULL) {
      if (kissat_shrink_block(h, beg, end_b, blvl, max_tr)) {
        u32 *ana_s = (u32 *)h->work_stk1;
        u32 uip_v = tmp[beg] >> 1;
        if ((u64)uip_v < cv && h->res_sz < cv) {
          ana_s[h->res_sz] = uip_v;
          h->res_sz = h->res_sz + 1ULL;
        }
      } else if (h->min_depth != 0ULL) {
        u64 mk2 = beg;
        while (mk2 < end_b) {
          u32 mlit = tmp[mk2];
          u32 root_v = mlit >> 1;
          if ((u64)root_v < cv && ((u32 *)h->reason)[root_v] != 0xFFFFFFFFu) {
            u32 rlvl = lvl[root_v];
            if ((u64)rlvl >= h->max_vars || (u64)rlvl >= h->cur_level ||
                ((u32 *)h->work_stk2)[rlvl] > 1u) {
              if (kissat_minimize_literal(h, mlit, false, true)) { tmp[mk2] = 0xFFFFFFFFu; }
            }
          }
          mk2 = mk2 + 1ULL;
        }
      }
    }
    beg = end_b;
  }
  u64 keep = 1ULL; u64 k = 1ULL;
  while (k < tlen) {
    if (tmp[k] != 0xFFFFFFFFu) { tmp[keep] = tmp[k]; keep = keep + 1ULL; }
    k = k + 1ULL;
  }
  u8 *mrk = (u8 *)h->mark;
  if (h->min_clr_full != 0ULL) {
    u64 v = 0ULL; while (v < cv) { mrk[v] = (u8)0; v = v + 1ULL; }
  } else {
    u32 *mclr = (u32 *)h->min_clr; u64 z = 0ULL;
    while (z < h->min_clr_len) {
      u32 z_v = mclr[z]; if ((u64)z_v < cv) { mrk[z_v] = (u8)0; }
      z = z + 1ULL;
    }
  }
  h->min_clr_len = 0ULL; h->min_clr_full = 0ULL; h->tmp_len = keep;
  if (keep > 2ULL) {
    u64 lo = 1ULL;
    u64 hi = keep - 1ULL;
    while (lo < hi) {
      u32 sw = tmp[lo]; tmp[lo] = tmp[hi]; tmp[hi] = sw;
      lo = lo + 1ULL; hi = hi - 1ULL;
    }
    u64 rb = 1ULL;
    while (rb < keep) {
      u32 rl = lvl[((u64)tmp[rb]) >> 1];
      u64 re = rb + 1ULL;
      while (re < keep && lvl[((u64)tmp[re]) >> 1] == rl) { re = re + 1ULL; }
      u64 rl_i = rb;
      u64 rh_i = re - 1ULL;
      while (rl_i < rh_i) {
        u32 sw = tmp[rl_i]; tmp[rl_i] = tmp[rh_i]; tmp[rh_i] = sw;
        rl_i = rl_i + 1ULL; rh_i = rh_i - 1ULL;
      }
      rb = re;
    }
  }
  h->min_removed = h->min_removed + (orig_tlen - keep);
  h->learned_lits = h->learned_lits + keep;
  return pre_glue;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Minimize
