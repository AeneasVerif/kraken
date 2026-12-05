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
# Kissat C0 Forward Subsumption & Strengthening (`Src/Forward.lean`)

Mirrors upstream `kissat/src/forward.c` (`9` live functions, DAG level `L4`):
- `kissat_remove_duplicated_binaries` (R4: `kissat_remove_duplicated_binaries`)
- `kissat_forward_flush_large` (R4: `kissat_forward_flush_large`)
- `kissat_forward_dense_roundtrip`
- `kissat_forward_reconnect_irredundant` (R4: `kissat_forward_reconnect_irredundant`)
- `kissat_forward_scan_literal` (R4: `kissat_forward_scan_literal`)
- `kissat_forward_check_clause` (R4: `kissat_forward_check_clause`)
- `kissat_forward_connect_subsumer` (R4: `kissat_forward_connect_subsumer`)
- `kissat_forward_collect_and_sort` (R4: `kissat_forward_collect_and_sort`)
- `kissat_forward_subsume_during_elimination` (R4: `kissat_forward_subsume_during_elimination`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Forward

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! forward "#include \"kissat_internal.h\"

extern void kissat_dec_clause_count(FullHdr *h, u32 hdr);
extern void kissat_mark_added_literal(FullHdr *h, u32 lit);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern u64 kissat_new_binary_clause(FullHdr *h, u32 a, u32 b);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern void kissat_flush_binary_watches(FullHdr *h);
extern u64 kissat_count_watches(FullHdr *h, u32 lit);
extern bool kissat_dense_flush_units(FullHdr *h);
extern void kissat_forward_mark_removed_clause(FullHdr *h, u32 cref);

bool kissat_remove_duplicated_binaries(FullHdr *h) {
  u64 nlits = h->cur_vars << 1; u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk; u8 *lm = (u8 *)h->lit_mark;
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values; u64 l = 0ULL;
  while (l < nlits) {
    if ((fl[l >> 1] & (FL_ACTIVE | FL_SUBSUME)) != (FL_ACTIVE | FL_SUBSUME)) {
      l = l + 1ULL; continue;
    }
    u64 off = (u64)wvec[l << 1]; u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) { l = l + 1ULL; continue; }
    u64 p = off; u64 q = off; u64 end = off + sz; bool unit_l = false;
    while (p < end) {
      u32 w0 = wstk[p]; p = p + 1ULL;
      if ((w0 & PW_BIN_FLAG) == 0u) {
        if (p < end) { wstk[q] = w0; wstk[q + 1ULL] = wstk[p]; q = q + 2ULL; p = p + 1ULL; }
        continue;
      }
      u32 ot = w0 & PW_LIT_MASK;
      if ((u64)ot < nlits && (fl[ot >> 1] & (FL_ACTIVE | FL_SUBSUME)) == (FL_ACTIVE | FL_SUBSUME)) {
        if (lm[ot] != (u8)0) {
          if (l < (u64)ot) {
            if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
            if (vals[(l >> 1) << 1] == (i8)0) { fl[l >> 1] = fl[l >> 1] | FL_ELIM_C; }
            if (vals[(ot >> 1) << 1] == (i8)0) { fl[ot >> 1] = fl[ot >> 1] | FL_ELIM_C; }
          }
        } else {
          if (lm[ot ^ 1u] != (u8)0) { unit_l = true; }
          lm[ot] = (u8)1;
          wstk[q] = w0; q = q + 1ULL;
        }
      } else {
        wstk[q] = w0; q = q + 1ULL;
      }
    }
    u64 c = off;
    while (c < q) {
      if ((wstk[c] & PW_BIN_FLAG) != 0u) { lm[wstk[c] & PW_LIT_MASK] = (u8)0; }
      c = c + 1ULL;
    }
    c = q; while (c < end) { wstk[c] = 0xFFFFFFFFu; c = c + 1ULL; }
    wvec[(l << 1) + 1ULL] = (u32)(q - off); h->wusable = h->wusable + (end - q);
    if (unit_l && !kissat_assign_unit(h, (u32)l)) { return false; }
    l = l + 1ULL;
  }
  return true;
}

void kissat_forward_flush_large(FullHdr *h) {
  u64 nlits = h->cur_vars << 1;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz > 0ULL) {
      u64 p = off;
      u64 q = off;
      u64 end = off + sz;
      while (p < end) {
        u32 w0 = wstk[p];
        p = p + 1ULL;
        if ((w0 & PW_BIN_FLAG) != 0u) {
          wstk[q] = w0;
          q = q + 1ULL;
        } else if (p < end) {
          p = p + 1ULL;
        }
      }
      u64 c = q;
      while (c < end) { wstk[c] = 0xFFFFFFFFu; c = c + 1ULL; }
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
      h->wusable = h->wusable + (end - q);
    }
    l = l + 1ULL;
  }
  if (h->wusable * 2ULL > h->wcap) { kissat_defrag_vectors(h); }
}

void kissat_forward_dense_roundtrip(FullHdr *h) {
  u64 cv = h->cur_vars;
  u64 nlits = cv << 1;
  if (nlits == 0ULL) { return; }
  kissat_forward_flush_large(h);
  if (h->num_binary == 0ULL || h->wcap == 0ULL) { return; }
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  i8 *vals = (i8 *)h->values;
  u8 *lm = (u8 *)h->lit_mark;
  u32 *pairs = (u32 *)h->scratch_buf;
  u64 scap_pairs = h->scratch_cap >> 1;
  u64 nb = 0ULL;
  bool overflow = false;
  u64 l = 0ULL;
  while (l < nlits && !overflow) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz > 0ULL) {
      i8 lv = vals[l];
      u64 p = off;
      u64 end = off + sz;
      while (p < end) {
        u32 w0 = wstk[p];
        p = p + 1ULL;
        if ((w0 & PW_BIN_FLAG) != 0u) {
          u32 ot = w0 & PW_LIT_MASK;
          if ((u64)ot < nlits && lm[ot] == (u8)0) {
            lm[ot] = (u8)1;
            if (lv <= (i8)0 && vals[ot] <= (i8)0 && l < (u64)ot) {
              if (nb < scap_pairs) {
                pairs[nb << 1] = (u32)l;
                pairs[(nb << 1) + 1ULL] = ot;
                nb = nb + 1ULL;
              } else {
                overflow = true;
                break;
              }
            }
          }
        } else if (p < end) {
          p = p + 1ULL;
        }
      }
      p = off;
      while (p < end) {
        u32 w0 = wstk[p];
        p = p + 1ULL;
        if ((w0 & PW_BIN_FLAG) != 0u) {
          u32 ot = w0 & PW_LIT_MASK;
          if ((u64)ot < nlits) { lm[ot] = (u8)0; }
        } else if (p < end) {
          p = p + 1ULL;
        }
      }
    }
    l = l + 1ULL;
  }
  if (overflow) {
    kissat_flush_binary_watches(h);
    return;
  }
  u64 rs = 0ULL;
  while (rs < nb) {
    u32 rl = pairs[rs << 1];
    u64 re = rs + 1ULL;
    while (re < nb && pairs[re << 1] == rl) { re = re + 1ULL; }
    u64 rn = re - rs;
    if (rn > 1ULL) {
      if (rn < 32ULL) {
        u64 ii = 1ULL;
        while (ii < rn) {
          u32 key = pairs[((rs + ii) << 1) + 1ULL];
          u64 jj = ii;
          while (jj > 0ULL && pairs[((rs + jj - 1ULL) << 1) + 1ULL] > key) {
            pairs[((rs + jj) << 1) + 1ULL] = pairs[((rs + jj - 1ULL) << 1) + 1ULL];
            jj = jj - 1ULL;
          }
          pairs[((rs + jj) << 1) + 1ULL] = key;
          ii = ii + 1ULL;
        }
      } else {
        u64 ii = rn >> 1;
        u64 he = rn;
        while (he > 1ULL) {
          u64 root = 0ULL;
          if (ii > 0ULL) {
            ii = ii - 1ULL;
            root = ii;
          } else {
            he = he - 1ULL;
            u32 tv = pairs[(rs << 1) + 1ULL];
            pairs[(rs << 1) + 1ULL] = pairs[((rs + he) << 1) + 1ULL];
            pairs[((rs + he) << 1) + 1ULL] = tv;
          }
          while ((root << 1) + 1ULL < he) {
            u64 ch = (root << 1) + 1ULL;
            u32 cv2 = pairs[((rs + ch) << 1) + 1ULL];
            if (ch + 1ULL < he) {
              u32 cv3 = pairs[((rs + ch + 1ULL) << 1) + 1ULL];
              if (cv3 > cv2) { ch = ch + 1ULL; cv2 = cv3; }
            }
            u32 rv = pairs[((rs + root) << 1) + 1ULL];
            if (rv < cv2) {
              pairs[((rs + root) << 1) + 1ULL] = cv2;
              pairs[((rs + ch) << 1) + 1ULL] = rv;
              root = ch;
            } else { break; }
          }
        }
      }
    }
    rs = re;
  }
  l = 0ULL;
  while (l < nlits) {
    wvec[l << 1] = 0u;
    wvec[(l << 1) + 1ULL] = 0u;
    l = l + 1ULL;
  }
  wstk[0] = 0u;
  h->wlen = 1ULL;
  h->wusable = 0ULL;
  h->num_binary = nb;
  u64 k = 0ULL;
  while (k < nb) {
    u32 a = pairs[k << 1];
    u32 b = pairs[(k << 1) + 1ULL];
    if (!kissat_push_watch(h, a, (b & PW_LIT_MASK) | PW_BIN_FLAG, 0u, 1u)) {
      h->oom = 1ULL;
      break;
    }
    if (!kissat_push_watch(h, b, (a & PW_LIT_MASK) | PW_BIN_FLAG, 0u, 1u)) {
      h->oom = 1ULL;
      break;
    }
    k = k + 1ULL;
  }
}

void kissat_forward_reconnect_irredundant(FullHdr *h) {
  kissat_forward_flush_large(h);
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u64 p = 0ULL;
  while (p < h->arena_len && h->oom == 0ULL) {
    u32 hdr = ar[p];
    u32 sz = ar[p + 2ULL];
    u64 np = (u64)kissat_arena_next(h, (u32)p);
    if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 3u) {
      bool sat = false;
      u32 k = 0u;
      while (k < sz) {
        if (vals[ar[p + 3ULL + (u64)k]] > (i8)0) { sat = true; break; }
        k = k + 1u;
      }
      if (sat) {
        kissat_dec_clause_count(h, hdr);
        ar[p] = hdr | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      } else {
        k = 0u;
        while (k < sz) {
          u32 l = ar[p + 3ULL + (u64)k];
          if (!kissat_push_watch(h, l, sz & PW_LIT_MASK, (u32)p, 2u)) {
            h->oom = 1ULL;
            break;
          }
          k = k + 1u;
        }
      }
    }
    p = np;
  }
}

u32 kissat_forward_scan_literal(FullHdr *h, u32 cref, u32 sz, u32 scan_lit, bool check_bins) {
  (void)sz;
  u32 *ar = (u32 *)h->arena;
  u8 *lm = (u8 *)h->lit_mark;
  i8 *vals = (i8 *)h->values;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 off = (u64)wvec[(u64)scan_lit << 1];
  u64 wsz = (u64)wvec[((u64)scan_lit << 1) + 1ULL];
  if (wsz == 0ULL) { return 0xFFFFFFFFu; }
  u64 nwatches = kissat_count_watches(h, scan_lit);
  if (nwatches == 0ULL || nwatches > 1000ULL) {
    return 0xFFFFFFFFu;
  }
  u64 steps = 1ULL + ((nwatches + 31ULL) >> 5);
  u64 end = off + wsz;
  u64 p = off;
  u64 q = off;
  u32 res = 0xFFFFFFFFu;
  while (p < end) {
    u32 w0 = wstk[p];
    p = p + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      wstk[q] = w0;
      q = q + 1ULL;
      if (check_bins) {
        u32 ot = w0 & PW_LIT_MASK;
        if (lm[ot] != (u8)0) { res = 0xFFFFFFFEu; break; }
        if ((ot ^ 1u) != scan_lit && lm[ot ^ 1u] != (u8)0) { res = ot ^ 1u; break; }
      }
      continue;
    }
    if (p >= end) { break; }
    u32 cr = wstk[p];
    p = p + 1ULL;
    steps = steps + 1ULL;
    u32 chdr = ar[cr];
    if ((chdr & PH_GARB) != 0u) { continue; }
    if (cr == cref || (chdr & PH_RED) != 0u) {
      wstk[q] = w0;
      wstk[q + 1ULL] = cr;
      q = q + 2ULL;
      continue;
    }
    u32 dsz = ar[(u64)cr + 2ULL];
    bool subs_d = true;
    u32 cand = 0xFFFFFFFFu;
    bool sat_cr = false;
    u32 j = 0u;
    while (j < dsz) {
      u32 dl = ar[(u64)cr + 3ULL + (u64)j];
      if (lm[dl] == (u8)0) {
        i8 dv = vals[dl];
        if (dv > (i8)0) {
          kissat_forward_mark_removed_clause(h, cr);
          kissat_dec_clause_count(h, chdr);
          ar[cr] = chdr | PH_GARB;
          h->arena_garbage = h->arena_garbage + 3ULL + (u64)dsz;
          sat_cr = true;
          break;
        }
        if (dv == (i8)0) {
          if (!subs_d) { cand = 0xFFFFFFFFu; break; }
          subs_d = false;
          if (lm[dl ^ 1u] == (u8)0) { break; }
          cand = dl ^ 1u;
        }
      }
      j = j + 1u;
    }
    if (sat_cr) { break; }
    wstk[q] = w0;
    wstk[q + 1ULL] = cr;
    q = q + 2ULL;
    if (subs_d) { res = 0xFFFFFFFEu; break; }
    // -- local bugfix: (c0_fix_all C0-C.1) record strengthener without breaking so a later
    // subsuming clause in the watch slice can still return 0xFFFFFFFEu.
    if (cand != 0xFFFFFFFFu) { res = cand; }
  }
  if (p != q) {
    while (p < end) { wstk[q] = wstk[p]; q = q + 1ULL; p = p + 1ULL; }
    u64 c = q;
    while (c < end) { wstk[c] = 0xFFFFFFFFu; c = c + 1ULL; }
    wvec[((u64)scan_lit << 1) + 1ULL] = (u32)(q - off);
    h->wusable = h->wusable + (end - q);
  }
  h->ant_sz = h->ant_sz + steps;
  return res;
}

bool kissat_forward_check_clause(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u8 *lm = (u8 *)h->lit_mark;
  i8 *vals = (i8 *)h->values;
  u32 *fl_c = (u32 *)h->flags;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 hdr = ar[cref];
  u32 sz = ar[(u64)cref + 2ULL];
  if ((hdr & (PH_GARB | PH_RED)) != 0u || sz < 3u) { return true; }
  bool sat = false;
  u32 non_false = 0u;
  u32 unit = 0xFFFFFFFFu;
  u32 i = 0u;
  while (i < sz) {
    u32 l = ar[(u64)cref + 3ULL + (u64)i];
    i8 vl = vals[l];
    if (vl > (i8)0) {
      kissat_forward_mark_removed_clause(h, cref);
      kissat_dec_clause_count(h, hdr);
      ar[cref] = hdr | PH_GARB;
      h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      sat = true;
      break;
    }
    if (vl == (i8)0) {
      lm[l] = (u8)1;
      unit = (non_false == 0u) ? l : (unit ^ l);
      non_false = non_false + 1u;
    }
    i = i + 1u;
  }
  if (sat || non_false <= 1u) {
    u32 ci = 0u;
    while (ci < sz) { lm[ar[(u64)cref + 3ULL + (u64)ci]] = (u8)0; ci = ci + 1u; }
  }
  if (sat) { return true; }
  if (non_false == 0u) {
    h->inconsistent = 1ULL;
    return false;
  }
  if (non_false == 1u) {
    kissat_forward_mark_removed_clause(h, cref);
    kissat_dec_clause_count(h, hdr);
    ar[cref] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    if (!kissat_assign_unit(h, unit)) { return false; }
    return kissat_dense_flush_units(h);
  }
  bool subsumed = false;
  u32 drop = 0xFFFFFFFFu;
  h->ant_sz = h->ant_sz + 1ULL;
  i = 0u;
  while (i < sz && !subsumed) {
    u32 l = ar[(u64)cref + 3ULL + (u64)i];
    if ((fl_c[l >> 1] & FL_ACTIVE) != 0u && vals[l] == (i8)0) {
      u32 r1 = kissat_forward_scan_literal(h, cref, sz, l, true);
      if (r1 == 0xFFFFFFFEu) { subsumed = true; break; }
      if (r1 != 0xFFFFFFFFu) { drop = r1; }
      u32 r2 = kissat_forward_scan_literal(h, cref, sz, l ^ 1u, false);
      if (r2 == 0xFFFFFFFEu) { subsumed = true; break; }
      if (r2 != 0xFFFFFFFFu) { drop = r2; }
    }
    i = i + 1u;
  }
  i = 0u;
  while (i < sz) { lm[ar[(u64)cref + 3ULL + (u64)i]] = (u8)0; i = i + 1u; }
  if (subsumed) {
    kissat_forward_mark_removed_clause(h, cref);
    kissat_dec_clause_count(h, hdr);
    ar[cref] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    h->fwd_sub_cnt = h->fwd_sub_cnt + 1ULL;
    return true;
  }
  if (drop == 0xFFFFFFFFu) { return true; }
  h->fwd_str_cnt = h->fwd_str_cnt + 1ULL;
  if (non_false == 2u) {
    u32 rem_u = unit ^ drop;
    kissat_forward_mark_removed_clause(h, cref);
    kissat_dec_clause_count(h, hdr);
    ar[cref] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    if (!kissat_assign_unit(h, rem_u)) { return false; }
    return kissat_dense_flush_units(h);
  }
  if (vals[(drop >> 1) << 1] == (i8)0) { fl_c[drop >> 1] = fl_c[drop >> 1] | FL_ELIM_C; }
  u32 nsz = 0u;
  i = 0u;
  while (i < sz) {
    u32 l = ar[(u64)cref + 3ULL + (u64)i];
    if (l != drop && vals[l] == (i8)0) { tmp[nsz] = l; nsz = nsz + 1u; }
    i = i + 1u;
  }
  if (nsz <= 2u) {
    u32 b0 = tmp[0];
    u32 b1 = tmp[1];
    u64 br = kissat_new_binary_clause(h, b0, b1);
    if (br == 20ULL) { return false; }
    if (br == 2ULL) { return true; }
    kissat_mark_added_literal(h, b0);
    kissat_mark_added_literal(h, b1);
    kissat_dec_clause_count(h, hdr);
    ar[cref] = hdr | PH_GARB | PH_SUBSUME;
    ar[(u64)cref + 3ULL] = b0;
    ar[(u64)cref + 4ULL] = b1;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    return true;
  }
  i = 0u;
  while (i < nsz) {
    ar[(u64)cref + 3ULL + (u64)i] = tmp[i];
    kissat_mark_added_literal(h, tmp[i]);
    i = i + 1u;
  }
  ar[(u64)cref + 2ULL] = nsz;
  ar[(u64)cref + 1ULL] = 2u;
  if ((hdr & PH_SHRK) == 0u) {
    ar[(u64)cref + 3ULL + (u64)sz - 1ULL] = 0xFFFFFFFFu;
    hdr = hdr | PH_SHRK;
    ar[cref] = hdr;
  }
  hdr = hdr | PH_SUBSUME;
  ar[cref] = hdr;
  return true;
}

void kissat_forward_connect_subsumer(FullHdr *h, u32 cref) {
  u32 *ar = (u32 *)h->arena;
  u32 *fl = (u32 *)h->flags;
  u32 hdr = ar[cref];
  u32 sz = ar[(u64)cref + 2ULL];
  if ((hdr & (PH_GARB | PH_RED)) != 0u || sz < 3u) { return; }
  u32 best_l = 0xFFFFFFFFu;
  u32 best_d = 0xFFFFFFFFu;
  bool all_sub = true;
  u32 i = 0u;
  while (i < sz) {
    u32 l = ar[(u64)cref + 3ULL + (u64)i];
    u32 fv = fl[l >> 1];
    if ((fv & FL_ACTIVE) != 0u) {
      if ((fv & FL_SUBSUME) == 0u) { all_sub = false; break; }
      u32 d = (u32)kissat_count_watches(h, l);
      if (best_l == 0xFFFFFFFFu || d <= best_d) { best_d = d; best_l = l; }
    }
    i = i + 1u;
  }
  if (all_sub && best_l != 0xFFFFFFFFu && best_d <= 1000u) {
    if (!kissat_push_watch(h, best_l, sz & PW_LIT_MASK, cref, 2u)) { h->oom = 1ULL; }
  }
}

u64 kissat_forward_collect_and_sort(FullHdr *h) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *rr = (u32 *)h->red_refs;
  u64 half = h->red_cap >> 1;
  u64 ncand = 0ULL;
  u64 p = 0ULL;
  while (p < h->arena_len) {
    u32 hdr = ar[p];
    u32 sz = ar[p + 2ULL];
    u64 np = (u64)kissat_arena_next(h, (u32)p);
    if ((hdr & (PH_GARB | PH_RED)) == 0u && sz >= 3u) {
      if ((hdr & PH_SUBSUME) != 0u) {
        hdr = hdr & (~PH_SUBSUME);
        ar[p] = hdr;
      }
      bool sat = false;
      u32 scnt = 0u;
      u32 k = 0u;
      while (k < sz) {
        u32 l = ar[p + 3ULL + (u64)k];
        if ((fl[l >> 1] & FL_SUBSUME) != 0u) { scnt = scnt + 1u; }
        if (vals[l] > (i8)0) { sat = true; break; }
        k = k + 1u;
      }
      if (sat) {
        kissat_forward_mark_removed_clause(h, (u32)p);
        kissat_dec_clause_count(h, hdr);
        ar[p] = hdr | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
      } else if (sz <= 1000u && scnt >= 2u && ncand < half) {
        rr[ncand] = (u32)p;
        ncand = ncand + 1ULL;
      }
    }
    p = np;
  }
  if (ncand > 1ULL && h->scratch_cap >= 1008ULL) {
    u32 *scr = (u32 *)h->scratch_buf;
    u64 b = 0ULL;
    while (b <= 1000ULL) { scr[b] = 0u; b = b + 1ULL; }
    u64 i = 0ULL;
    while (i < ncand) {
      u32 cr = rr[i];
      rr[half + i] = cr;
      u32 sz = ar[(u64)cr + 2ULL];
      if (sz <= 1000u) { scr[sz] = scr[sz] + 1u; }
      i = i + 1ULL;
    }
    u32 sum = 0u;
    b = 0ULL;
    while (b <= 1000ULL) {
      u32 cnt = scr[b];
      scr[b] = sum;
      sum = sum + cnt;
      b = b + 1ULL;
    }
    i = 0ULL;
    while (i < ncand) {
      u32 cr = rr[i];
      u32 sz = ar[(u64)cr + 2ULL];
      if (sz <= 1000u) {
        u64 pos = (u64)scr[sz];
        if (pos < ncand) {
          rr[half + pos] = cr;
          scr[sz] = (u32)(pos + 1ULL);
        }
      }
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < ncand) { rr[i] = rr[half + i]; i = i + 1ULL; }
  }
  return ncand;
}

u64 kissat_forward_subsume_during_elimination(FullHdr *h, u64 budget) {
  if (budget == 0ULL) { kissat_forward_reconnect_irredundant(h); return 1ULL; }
  if (!kissat_remove_duplicated_binaries(h)) { return 20ULL; }
  if (!kissat_dense_flush_units(h)) { return 20ULL; }
  u64 saved_prop = h->propagated;
  u64 ncand = kissat_forward_collect_and_sort(h);
  if (ncand == 0ULL) {
    u32 *fl = (u32 *)h->flags;
    u64 cv = h->cur_vars;
    u64 v = 0ULL;
    while (v < cv) { fl[v] = fl[v] & (~FL_SUBSUME); v = v + 1ULL; }
    kissat_forward_reconnect_irredundant(h);
    return (h->inconsistent != 0ULL) ? 20ULL : 2ULL;
  }
  kissat_forward_flush_large(h);
  u32 *rr = (u32 *)h->red_refs;
  u32 *ar = (u32 *)h->arena;
  u64 i = 0ULL;
  u64 rem = budget;
  h->ant_sz = 0ULL;
  while (i < ncand && rem > 0ULL && h->oom == 0ULL && h->inconsistent == 0ULL) {
    u32 cr = rr[i];
    h->ant_sz = 0ULL;
    if (!kissat_forward_check_clause(h, cr)) { h->ant_sz = 0ULL; return 20ULL; }
    u64 used = (h->ant_sz > 0ULL) ? h->ant_sz : 1ULL;
    rem = (rem > used) ? (rem - used) : 0ULL;
    if (h->oom == 0ULL && h->inconsistent == 0ULL && (ar[cr] & PH_GARB) == 0u) {
      kissat_forward_connect_subsumer(h, cr);
    }
    i = i + 1ULL;
  }
  h->ant_sz = 0ULL;
  bool reactivated = false;
  if (h->oom == 0ULL && h->inconsistent == 0ULL) {
    u32 *fl = (u32 *)h->flags;
    u64 cv = h->cur_vars;
    u64 v = 0ULL;
    while (v < cv) { fl[v] = fl[v] & (~FL_SUBSUME); v = v + 1ULL; }
    if (ncand >= (h->red_cap >> 1)) { reactivated = true; }
    u64 q = i;
    while (q < ncand) {
      u32 qcr = rr[q];
      u32 qhdr = ar[qcr];
      if ((qhdr & PH_GARB) == 0u) {
        u32 qsz = ar[(u64)qcr + 2ULL];
        u32 qk = 0u;
        while (qk < qsz) {
          u32 lv = ar[(u64)qcr + 3ULL + (u64)qk] >> 1;
          if ((u64)lv < cv && (fl[lv] & FL_SUBSUME) == 0u) {
            fl[lv] = fl[lv] | FL_SUBSUME;
            reactivated = true;
          }
          qk = qk + 1u;
        }
      }
      q = q + 1ULL;
    }
    u64 p = 0ULL;
    while (p < h->arena_len) {
      u32 hdr = ar[p];
      u32 sz = ar[p + 2ULL];
      u64 np = (u64)kissat_arena_next(h, (u32)p);
      if ((hdr & PH_SUBSUME) != 0u) {
        ar[p] = hdr & (~PH_SUBSUME);
        if ((hdr & PH_GARB) == 0u) {
          u32 k = 0u;
          while (k < sz) {
            u32 lk = ar[p + 3ULL + (u64)k];
            u32 lv = lk >> 1;
            if ((u64)lv < cv && (fl[lv] & FL_SUBSUME) == 0u) {
              fl[lv] = fl[lv] | FL_SUBSUME;
              reactivated = true;
            }
            k = k + 1u;
          }
        } else if (sz >= 2u) {
          u32 l0 = ar[p + 3ULL];
          u32 l1 = ar[p + 4ULL];
          u32 v0 = l0 >> 1;
          u32 v1 = l1 >> 1;
          if ((u64)v0 < cv && (fl[v0] & FL_SUBSUME) == 0u) {
            fl[v0] = fl[v0] | FL_SUBSUME;
            reactivated = true;
          }
          if ((u64)v1 < cv && (fl[v1] & FL_SUBSUME) == 0u) {
            fl[v1] = fl[v1] | FL_SUBSUME;
            reactivated = true;
          }
        }
      }
      p = np;
    }
  } else {
    reactivated = true;
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  kissat_forward_reconnect_irredundant(h);
  if (saved_prop < h->propagated && saved_prop <= h->trail_end) {
    h->propagated = saved_prop;
  }
  if (!kissat_dense_flush_units(h)) { return 20ULL; }
  return (h->inconsistent != 0ULL) ? 20ULL : (reactivated ? 1ULL : 2ULL);
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Forward
