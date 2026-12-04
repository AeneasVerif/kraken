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
# Kissat C0 1-UIP Conflict Deduction & On-the-Fly Strengthening (OTFS) (`Src/Deduce.lean`)

Mirrors upstream `kissat/src/deduce.c, strengthen.c` (`7` live functions, DAG level `L1`):
- `kissat_analyze_literal` (R4: `kissat_analyze_literal`)
- `kissat_analyze_reason` (R4: `kissat_analyze_reason`)
- `kissat_reset_analyzed` (R4: `kissat_reset_analyzed`)
- `kissat_large_on_the_fly_strengthen` (R4: `kissat_large_on_the_fly_strengthen`)
- `kissat_binary_on_the_fly_strengthen` (R4: `kissat_binary_on_the_fly_strengthen`)
- `kissat_on_the_fly_subsume` (R4: `kissat_on_the_fly_subsume`)
- `kissat_deduce_first_uip_clause` (R4: `kissat_deduce_first_uip_clause`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! deduce "#include \"kissat_internal.h\"

extern void kissat_dec_clause_count(FullHdr *h, u32 hdr);
extern void kissat_mark_added_literal(FullHdr *h, u32 lit);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_unwatch_large(FullHdr *h, u32 lit, u32 cref);
extern void kissat_record_glue_used(FullHdr *h, u64 glue);

bool kissat_analyze_literal(FullHdr *h, u32 l, u32 skip_var) {
  u8 *mrk = (u8 *)h->mark;
  u32 *lvl = (u32 *)h->level;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *ana = (u32 *)h->work_stk1;
  u32 cur_lvl = (u32)h->cur_level;
  u32 v = l >> 1;
  if ((u64)v >= h->cur_vars) { return false; }
  u32 vlvl = lvl[v];
  if (vlvl == 0u) { return true; }
  if (vlvl > cur_lvl) { return false; }
  h->ant_sz = h->ant_sz + 1ULL;
  if (v != skip_var && mrk[v] == (u8)0) {
    mrk[v] = (u8)1;
    if (h->min_clr_len < h->cur_vars) {
      ana[h->min_clr_len] = v;
      h->min_clr_len = h->min_clr_len + 1ULL;
    }
    h->res_sz = h->res_sz + 1ULL;
    if (vlvl == cur_lvl) {
      h->tmp_cnt = h->tmp_cnt + 1ULL;
    } else {
      if (h->tmp_len >= h->cur_vars) { return false; }
      tmp[h->tmp_len] = l;
      h->tmp_len = h->tmp_len + 1ULL;
    }
  }
  return true;
}

bool kissat_analyze_reason(FullHdr *h, u32 rsn, u32 skip_var) {
  if (rsn == 0xFFFFFFFFu) { return false; }
  if ((rsn & PW_BIN_FLAG) != 0u) {
    return kissat_analyze_literal(h, rsn & PW_LIT_MASK, skip_var);
  }
  u32 *ar = (u32 *)h->arena;
  if ((u64)rsn + 3ULL > h->arena_len) { return false; }
  u32 hdr = ar[rsn];
  u32 sz = ar[(u64)rsn + 2ULL];
  if (sz < 3u || (u64)rsn + 3ULL + (u64)sz > h->arena_len) { return false; }
  if ((hdr & PH_RED) != 0u) {
    u64 glue = (u64)(hdr & PH_GLUE_MASK);
    if (glue > 1ULL) {
      u32 *lv = (u32 *)h->level;
      u32 *ftrl = (u32 *)h->frame_trail;
      u32 *mclr = (u32 *)h->min_clr;
      u64 cv = h->cur_vars;
      u64 ng = 0ULL;
      u32 k = 0u;
      while (k < sz) {
        u64 kv = (u64)(ar[(u64)rsn + 3ULL + (u64)k] >> 1);
        if (kv < cv) {
          u64 kl = (u64)lv[kv];
          if (kl <= h->cur_level && (ftrl[kl] & 0x80000000u) == 0u) {
            ftrl[kl] = ftrl[kl] | 0x80000000u;
            mclr[ng] = (u32)kl;
            ng = ng + 1ULL;
            if (ng >= glue) { break; }
          }
        }
        k = k + 1u;
      }
      u64 ui = 0ULL;
      while (ui < ng) {
        u32 ml = mclr[ui];
        ftrl[ml] = ftrl[ml] & 0x7FFFFFFFu;
        ui = ui + 1ULL;
      }
      if (ng > 0ULL && ng < glue) {
        hdr = (hdr & (~PH_GLUE_MASK)) | (u32)ng;
        ar[rsn] = hdr;
        glue = ng;
      }
    }
    if (h->probing == 0ULL) { kissat_record_glue_used(h, glue); }
    u32 old_u = (hdr >> 27) & 31u;
    if (31u > old_u) { ar[rsn] = (hdr & 0x07FFFFFFu) | (31u << 27); }
  }
  u8 *mrk = (u8 *)h->mark;
  u32 *lvl = (u32 *)h->level;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *ana = (u32 *)h->work_stk1;
  u64 cv = h->cur_vars;
  u32 cur_lvl = (u32)h->cur_level;
  u64 ant = h->ant_sz;
  u64 rsz = h->res_sz;
  u64 mcl = h->min_clr_len;
  u64 tcnt = h->tmp_cnt;
  u64 tlen = h->tmp_len;
  u64 rbase = (u64)rsn + 3ULL;
  u32 i = 0u;
  while (i < sz) {
    u32 l = ar[rbase + (u64)i];
    u32 v = l >> 1;
    if ((u64)v >= cv) {
      h->ant_sz = ant; h->res_sz = rsz; h->min_clr_len = mcl;
      h->tmp_cnt = tcnt; h->tmp_len = tlen;
      return false;
    }
    u32 vlvl = lvl[v];
    if (vlvl != 0u) {
      if (vlvl > cur_lvl) {
        h->ant_sz = ant; h->res_sz = rsz; h->min_clr_len = mcl;
        h->tmp_cnt = tcnt; h->tmp_len = tlen;
        return false;
      }
      ant = ant + 1ULL;
      if (v != skip_var && mrk[v] == (u8)0) {
        mrk[v] = (u8)1;
        if (mcl < cv) {
          ana[mcl] = v;
          mcl = mcl + 1ULL;
        }
        rsz = rsz + 1ULL;
        if (vlvl == cur_lvl) {
          tcnt = tcnt + 1ULL;
        } else {
          if (tlen >= cv) {
            h->ant_sz = ant; h->res_sz = rsz; h->min_clr_len = mcl;
            h->tmp_cnt = tcnt; h->tmp_len = tlen;
            return false;
          }
          tmp[tlen] = l;
          tlen = tlen + 1ULL;
        }
      }
    }
    i = i + 1u;
  }
  h->ant_sz = ant;
  h->res_sz = rsz;
  h->min_clr_len = mcl;
  h->tmp_cnt = tcnt;
  h->tmp_len = tlen;
  return true;
}

void kissat_reset_analyzed(FullHdr *h) {
  u8 *mrk = (u8 *)h->mark;
  u32 *ana = (u32 *)h->work_stk1;
  u64 cv = h->cur_vars;
  u64 i = 0ULL;
  while (i < h->min_clr_len) {
    u32 v = ana[i];
    if ((u64)v < cv) { mrk[v] = (u8)0; }
    i = i + 1ULL;
  }
  h->min_clr_len = 0ULL;
}

bool kissat_large_on_the_fly_strengthen(FullHdr *h, u32 cref, u32 uip) {
  u32 *ar = (u32 *)h->arena;
  u32 *lvl = (u32 *)h->level;
  u64 cb = (u64)cref + 3ULL;
  u32 l0 = ar[cb]; u32 l1 = ar[cb + 1ULL];
  if (l0 == uip) { l0 = l1; }
  else if (l1 != uip) { return false; }
  u32 old_sz = ar[(u64)cref + 2ULL];
  u32 cnt = 1u; u32 i = 2u;
  while (i < old_sz) {
    if (lvl[ar[cb + (u64)i] >> 1] > 0u) {
      cnt = cnt + 1u;
      if (cnt >= 3u) { break; }
    }
    i = i + 1u;
  }
  if (cnt < 3u) { return false; }
  u32 hl_pre = 0u; u32 nl1_pre = uip;
  i = 2u;
  while (i < old_sz) {
    u32 ot = ar[cb + (u64)i];
    u32 cl = lvl[ot >> 1];
    if (cl > hl_pre) { hl_pre = cl; nl1_pre = ot; }
    i = i + 1u;
  }
  if (h->wcap - h->wlen < 2ULL) {
    if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
    if (h->wcap - h->wlen < 2ULL) { h->oom = 1ULL; return false; }
  }
  if (!kissat_push_watch(h, nl1_pre, l0 & PW_LIT_MASK, cref, 2u)) {
    h->oom = 1ULL; return false;
  }
  ar[cb] = l0; ar[cb + 1ULL] = uip;
  kissat_unwatch_large(h, uip, cref);
  u32 new_sz = 1u; u32 hp = 1u; u32 hl = 0u;
  i = 2u;
  while (i < old_sz) {
    u32 ot = ar[cb + (u64)i];
    u32 cl = lvl[ot >> 1];
    if (cl > 0u) {
      ar[cb + (u64)new_sz] = ot;
      if (cl > hl) { hl = cl; hp = new_sz; }
      new_sz = new_sz + 1u;
    }
    i = i + 1u;
  }
  u32 hdr = ar[cref];
  ar[(u64)cref + 2ULL] = new_sz; ar[(u64)cref + 1ULL] = 2u;
  if ((hdr & 0x00400000u) != 0u) {
    if ((hdr & 0x7FFFFu) >= new_sz) {
      hdr = (hdr & (~0x7FFFFu)) | (new_sz - 1u);
      ar[cref] = hdr;
    }
  } else {
    u32 *fl_ot = (u32 *)h->flags;
    fl_ot[uip >> 1] = fl_ot[uip >> 1] | FL_ELIM_C;
    u32 oi_ot = 1u;
    while (oi_ot < new_sz) {
      kissat_mark_added_literal(h, ar[cb + (u64)oi_ot]);
      oi_ot = oi_ot + 1u;
    }
  }
  if ((hdr & PH_SHRK) == 0u) {
    ar[cref] = hdr | PH_SHRK;
    ar[cb + (u64)old_sz - 1ULL] = 0xFFFFFFFFu;
  }
  if (hp != 1u) {
    u32 t = ar[cb + 1ULL]; ar[cb + 1ULL] = ar[cb + (u64)hp];
    ar[cb + (u64)hp] = t;
  }
  u32 nl1 = ar[cb + 1ULL];
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  if ((cref & PW_BIN_FLAG) == 0u) {
    u64 off = (u64)wvec[(u64)l0 << 1];
    u64 sz = (u64)wvec[((u64)l0 << 1) + 1ULL];
    if (sz >= 2ULL) {
      u64 p = off + sz;
      u64 off2 = off + 2ULL;
      while (p >= off2) {
        u32 w = wstk[p - 1ULL];
        if (w == cref) { wstk[p - 2ULL] = nl1 & PW_LIT_MASK; break; }
        p = p - 2ULL + (u64)(w >> 31);
      }
    }
  }
  h->otfs_cnt = h->otfs_cnt + 1ULL;
  return true;
}

bool kissat_binary_on_the_fly_strengthen(FullHdr *h, u32 cref, u32 uip) {
  u32 *ar = (u32 *)h->arena;
  u32 *lvl = (u32 *)h->level;
  u32 old_sz = ar[(u64)cref + 2ULL];
  u32 f0 = 0xFFFFFFFFu; u32 f1 = 0xFFFFFFFFu;
  u32 i = 0u;
  while (i < old_sz) {
    u32 ot = ar[(u64)cref + 3ULL + (u64)i];
    if (ot != uip && lvl[ot >> 1] > 0u) {
      if (f0 == 0xFFFFFFFFu) { f0 = ot; } else { f1 = ot; break; }
    }
    i = i + 1u;
  }
  if (f0 == 0xFFFFFFFFu || f1 == 0xFFFFFFFFu) { return false; }
  bool has_bin = false;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 sa = (u64)wvec[((u64)f0 << 1) + 1ULL];
  u64 sb = (u64)wvec[((u64)f1 << 1) + 1ULL];
  u32 src = (sa <= sb) ? f0 : f1;
  u32 tgt = (sa <= sb) ? f1 : f0;
  u64 p = (u64)wvec[(u64)src << 1];
  u64 pend = p + (u64)wvec[((u64)src << 1) + 1ULL];
  while (p < pend) {
    u32 w0 = wstk[p];
    if ((w0 & PW_BIN_FLAG) != 0u) {
      if ((w0 & PW_LIT_MASK) == tgt) { has_bin = true; break; }
      p = p + 1ULL;
    } else {
      p = p + 2ULL;
    }
  }
  if (!has_bin) {
    if (h->wcap - h->wlen < 2ULL) {
      if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
      if (h->wcap - h->wlen < 2ULL) { h->oom = 1ULL; return false; }
    }
    u32 b0 = (f1 & PW_LIT_MASK) | PW_BIN_FLAG;
    u32 b1 = (f0 & PW_LIT_MASK) | PW_BIN_FLAG;
    if (!kissat_push_watch(h, f0, b0, 0u, 1u) ||
        !kissat_push_watch(h, f1, b1, 0u, 1u)) {
      h->oom = 1ULL; return false;
    }
    h->num_binary = h->num_binary + 1ULL;
  }
  u32 hdr_bot = ar[cref];
  kissat_unwatch_large(h, ar[(u64)cref + 3ULL], cref);
  kissat_unwatch_large(h, ar[(u64)cref + 4ULL], cref);
  u32 *fl_bot = (u32 *)h->flags;
  if ((hdr_bot & PH_RED) == 0u) {
    fl_bot[uip >> 1] = fl_bot[uip >> 1] | FL_ELIM_C;
  }
  kissat_mark_added_literal(h, f0);
  kissat_mark_added_literal(h, f1);
  u64 gsz = (u64)kissat_arena_next(h, cref) - (u64)cref;
  kissat_dec_clause_count(h, hdr_bot);
  ar[cref] = hdr_bot | PH_GARB;
  h->arena_garbage = h->arena_garbage + gsz;
  h->confl_type = 1ULL; h->confl_lit0 = (u64)f0; h->confl_lit1 = (u64)f1;
  h->confl_ref = 0xFFFFFFFFULL;
  h->otfs_cnt = h->otfs_cnt + 1ULL;
  return true;
}

void kissat_on_the_fly_subsume(FullHdr *h, u32 new_confl, u64 old_ctype, u64 old_cref,
    bool to_bin) {
  if (old_ctype != 2ULL || old_cref == 0xFFFFFFFFULL) { return; }
  u32 *ar = (u32 *)h->arena;
  u32 dhdr = ar[old_cref];
  if ((dhdr & PH_GARB) != 0u) { return; }
  ar[old_cref] = dhdr | PH_GARB;
  h->arena_garbage = h->arena_garbage + 3ULL + (u64)ar[old_cref + 2ULL];
  if ((dhdr & PH_RED) != 0u) {
    if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
    if (!to_bin) {
      u32 chdr = ar[new_confl];
      if ((chdr & PH_RED) != 0u) {
        u32 cg = chdr & PH_GLUE_MASK;
        u32 dg = dhdr & PH_GLUE_MASK;
        if (cg > dg) { ar[new_confl] = (chdr & (~PH_GLUE_MASK)) | dg; }
      }
    }
  } else {
    if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
    if (!to_bin && (ar[new_confl] & PH_RED) != 0u) {
      ar[new_confl] = ar[new_confl] & (~PH_RED);
      if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
      h->num_irred = h->num_irred + 1ULL;
    }
  }
}

u64 kissat_deduce_first_uip_clause(FullHdr *h) {
  h->tmp_cnt = 0ULL; h->tmp_len = 1ULL; h->min_clr_len = 0ULL;
  h->ant_sz = 0ULL; h->res_sz = 0ULL;
  bool seed_ok = false;
  if (h->confl_type == 1ULL) {
    seed_ok = kissat_analyze_literal(h, (u32)h->confl_lit0, 0xFFFFFFFFu) &&
              kissat_analyze_literal(h, (u32)h->confl_lit1, 0xFFFFFFFFu);
  } else if (h->confl_ref + 3ULL <= h->arena_len) {
    seed_ok = kissat_analyze_reason(h, (u32)h->confl_ref, 0xFFFFFFFFu);
  }
  u64 init_res_sz = h->res_sz;
  u64 tcnt = h->tmp_cnt;
  if (!seed_ok || tcnt == 0ULL) {
    kissat_reset_analyzed(h);
    if (seed_ok && h->tmp_len == 1ULL) { return 20ULL; }
    return 0ULL;
  }
  u8 *mrk = (u8 *)h->mark; u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason; u32 *trl = (u32 *)h->trail;
  u32 *tmp = (u32 *)h->tmp_lits;
  u64 cv = h->cur_vars;
  u32 cur_lvl = (u32)h->cur_level; u64 idx = h->trail_end;
  u32 uip_lit = 0xFFFFFFFFu; u64 resolved = 0ULL;
  while (tcnt > 0ULL) {
    if (idx == 0ULL) { kissat_reset_analyzed(h); return 0ULL; }
    idx = idx - 1ULL;
    u32 p = trl[idx]; u32 pv = p >> 1;
    if ((u64)pv >= cv) { kissat_reset_analyzed(h); return 0ULL; }
    if (mrk[pv] != (u8)0 && lvl[pv] == cur_lvl) {
      tcnt = tcnt - 1ULL;
      h->tmp_cnt = tcnt;
      if (tcnt == 0ULL) { uip_lit = p ^ 1u; break; }
      u32 rsn = rsns[pv]; h->ant_sz = 0ULL; resolved = resolved + 1ULL;
      if (!kissat_analyze_reason(h, rsn, pv)) { kissat_reset_analyzed(h); return 0ULL; }
      tcnt = h->tmp_cnt;
      u64 rsz = h->res_sz;
      if (rsz > 0ULL) { rsz = rsz - 1ULL; h->res_sz = rsz; }
      u64 asz = h->ant_sz;
      if (asz >= 3ULL && rsz < asz && (rsn & PW_BIN_FLAG) == 0u) {
        u64 old_ct = h->confl_type; u64 old_cr = h->confl_ref;
        if (asz == 3ULL) {
          if (kissat_binary_on_the_fly_strengthen(h, rsn, p)) {
            u32 *ar = (u32 *)h->arena;
            bool rsn_red = ((ar[rsn] & PH_RED) != 0u);
            if (rsn_red) {
              if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
            } else {
              if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
            }
            if (resolved == 1ULL && h->res_sz < init_res_sz) {
              kissat_on_the_fly_subsume(h, 0u, old_ct, old_cr, true);
            }
            h->res_sz = h->min_clr_len; kissat_reset_analyzed(h); return 2ULL;
          }
        } else if (kissat_large_on_the_fly_strengthen(h, rsn, p)) {
          h->confl_type = 2ULL; h->confl_ref = (u64)rsn;
          if (resolved == 1ULL && h->res_sz < init_res_sz) {
            kissat_on_the_fly_subsume(h, rsn, old_ct, old_cr, false);
          }
          h->res_sz = h->min_clr_len; kissat_reset_analyzed(h); return 2ULL;
        }
      }
    }
  }
  if (uip_lit == 0xFFFFFFFFu) { kissat_reset_analyzed(h); return 0ULL; }
  tmp[0] = uip_lit;
  h->res_sz = h->min_clr_len;
  kissat_reset_analyzed(h);
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Deduce
