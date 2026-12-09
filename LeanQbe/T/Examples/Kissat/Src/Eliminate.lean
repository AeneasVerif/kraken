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
# Kissat C0 Bounded Variable Elimination (BVE) & Resolution (`Src/Eliminate.lean`)

Mirrors upstream `kissat/src/eliminate.c, resolve.c` (`16` live functions, DAG level `L5`):
- `kissat_bve_collect_occurrences` (R4: `kissat_bve_collect_occurrences`)
- `kissat_bve_weaken_clauses` (R4: `kissat_bve_weaken_clauses`)
- `kissat_bve_commit_resolvents` (R4: `kissat_bve_commit_resolvents`)
- `kissat_bve_extend_need` (R4: `kissat_bve_extend_need`)
- `kissat_bve_weaken_unit` (R4: `kissat_bve_weaken_unit`)
- `kissat_eliminate_variable` (R4: `kissat_eliminate_variable`)
- `kissat_eliminate_variable_score` (R4: `kissat_eliminate_variable_score`)
- `kissat_elim_heap_up` (R4: `kissat_elim_heap_up`)
- `kissat_elim_heap_down` (R4: `kissat_elim_heap_down`)
- `kissat_elim_heap_push` (R4: `kissat_elim_heap_push`)
- `kissat_elim_heap_pop` (R4: `kissat_elim_heap_pop`)
- `kissat_eliminate_variables` (R4: `kissat_eliminate_variables`)
- `kissat_has_elim_candidates`
- `kissat_eliminate` (R4: `kissat_eliminate`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! eliminate "#include \"kissat_internal.h\"

extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_to_u64(u64 a);
extern u64 kissat_nlogpown(u64 count, u64 exponent);
extern u64 kissat_scale_delta(FullHdr *h, u64 delta);
extern u64 kissat_elim_delta_ticks(FullHdr *h, bool initial);
extern void kissat_dec_clause_count(FullHdr *h, u32 hdr);
extern void kissat_mark_added_literal(FullHdr *h, u32 lit);
extern u64 kissat_allocate_clause(FullHdr *h, u32 sz, u32 glue, bool red);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_remove_binary_watch(FullHdr *h, u32 lit, u32 other);
extern void kissat_delete_binary(FullHdr *h, u32 a, u32 b);
extern void kissat_deactivate_variable(FullHdr *h, u32 v, u32 flag);
extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern u64 kissat_new_binary_clause(FullHdr *h, u32 a, u32 b);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern void kissat_set_watermark(FullHdr *h, u64 kind, u64 val);
extern void kissat_classify(FullHdr *h);
extern void kissat_flush_large_connected(FullHdr *h);
extern void kissat_dense_collect(FullHdr *h);
extern bool kissat_weaken_binary(FullHdr *h, u32 blk_lit, u32 other);
extern bool kissat_weaken_clause(FullHdr *h, u32 blk_lit, u32 cref);
extern bool kissat_enter_dense_mode_extended(FullHdr *h, bool connect_large);
extern u64 kissat_resume_sparse_mode(FullHdr *h);
extern bool kissat_dense_propagate(FullHdr *h);
extern u64 kissat_forward_subsume_during_elimination(FullHdr *h, u64 budget);
extern u64 kissat_eliminate_variable_score(FullHdr *h, u32 v);
extern void kissat_elim_heap_up(FullHdr *h, u64 hlen, u32 v);
extern void kissat_elim_heap_down(FullHdr *h, u64 hlen, u32 v);
extern u64 kissat_elim_heap_push(FullHdr *h, u64 hlen, u32 v);
extern void kissat_find_gates_dir(FullHdr *h, u32 v, u32 np, u32 nn, bool swap);

void kissat_elim_heap_update(FullHdr *h, u64 hlen, u32 v) {
  u64 cv = h->cur_vars;
  u64 mv = h->max_vars;
  if ((u64)v >= cv || hlen > cv) { return; }
  u32 *hp = (u32 *)h->work_stk1;
  u32 pos = hp[mv + (u64)v];
  if ((u64)pos >= hlen) { return; }
  u64 *keys = (u64 *)h->sim_sig;
  u64 old_k = keys[v];
  u64 nk = kissat_eliminate_variable_score(h, v);
  keys[v] = nk;
  if (nk > old_k) { kissat_elim_heap_up(h, hlen, v); }
  else if (nk < old_k) { kissat_elim_heap_down(h, hlen, v); }
}

u32 kissat_generate_resolvent_pair_lit(FullHdr *h, u32 l0, u32 pc, u32 nc) {
  u32 *ar = (u32 *)h->arena; u8 *lm = (u8 *)h->lit_mark; u32 *tmp = (u32 *)h->tmp_lits;
  i8 *vals = (i8 *)h->values; u32 *fl = (u32 *)h->flags; u32 *scr = (u32 *)h->scratch_buf;
  u64 cv = h->cur_vars;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
  u32 l1 = l0 ^ 1u;

  if ((pc & PW_BIN_FLAG) != 0u) {
    u32 l = pc & PW_LIT_MASK;
    if (vals[l] == (i8)0) { lm[l] = (u8)1; }
  } else {
    u32 psz = ar[(u64)pc + 2ULL]; u32 i = 0u;
    while (i < psz) {
      u32 l = ar[(u64)pc + 3ULL + (u64)i];
      if (l != l0 && vals[l] == (i8)0) { lm[l] = (u8)1; }
      i = i + 1u;
    }
  }

  u32 rlen = 0u; bool taut = false;
  if ((nc & PW_BIN_FLAG) != 0u) {
    u32 l = nc & PW_LIT_MASK;
    i8 vl = vals[l];
    if (vl > (i8)0) { taut = true; }
    else if (vl == (i8)0 && lm[l] == (u8)0) {
      if (lm[l ^ 1u] != (u8)0) { taut = true; }
      else { lm[l] = (u8)2; tmp[rlen] = l; rlen = rlen + 1u; }
    }
  } else {
    u32 nsz = ar[(u64)nc + 2ULL]; u32 i = 0u;
    while (i < nsz) {
      u32 l = ar[(u64)nc + 3ULL + (u64)i];
      if (l != l1) {
        i8 vl = vals[l];
        if (vl > (i8)0) {
          u32 nhdr = ar[nc];
          if ((nhdr & PH_GARB) == 0u) {
            kissat_dec_clause_count(h, nhdr);
            ar[nc] = nhdr | PH_GARB;
            h->arena_garbage = h->arena_garbage + 3ULL + (u64)nsz;
            u32 qk = 0u;
            while (qk < nsz) {
              u32 lk = ar[(u64)nc + 3ULL + (u64)qk];
              if (lk != l) {
                u32 uv = lk >> 1;
                if ((u64)uv < cv && (fl[uv] & FL_ACTIVE) != 0u &&
                    (fl[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
                  if ((nhdr & PH_RED) == 0u) { fl[uv] = fl[uv] | FL_ELIM_C; }
                  scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], uv);
                }
              }
              qk = qk + 1u;
            }
          }
          taut = true; break;
        }
        if (vl == (i8)0 && lm[l] == (u8)0) {
          if (lm[l ^ 1u] != (u8)0) { taut = true; break; }
          lm[l] = (u8)2; tmp[rlen] = l; rlen = rlen + 1u;
        }
      }
      i = i + 1u;
    }
  }

  if (!taut) {
    if ((pc & PW_BIN_FLAG) != 0u) {
      u32 l = pc & PW_LIT_MASK;
      if (vals[l] == (i8)0 && lm[l] == (u8)1) {
        lm[l] = (u8)3; tmp[rlen] = l; rlen = rlen + 1u;
      }
    } else {
      u32 psz = ar[(u64)pc + 2ULL]; u32 i = 0u;
      while (i < psz) {
        u32 l = ar[(u64)pc + 3ULL + (u64)i];
        if (l != l0 && vals[l] == (i8)0 && lm[l] == (u8)1) {
          lm[l] = (u8)3; tmp[rlen] = l; rlen = rlen + 1u;
        }
        i = i + 1u;
      }
    }
  }
  bool ul_in_c = (!taut && rlen == 1u && lm[tmp[0]] == (u8)3);

  if ((pc & PW_BIN_FLAG) != 0u) {
    lm[pc & PW_LIT_MASK] = (u8)0;
  } else {
    u32 psz = ar[(u64)pc + 2ULL]; u32 i = 0u;
    while (i < psz) { lm[ar[(u64)pc + 3ULL + (u64)i]] = (u8)0; i = i + 1u; }
  }
  u32 k = 0u; while (k < rlen) { lm[tmp[k]] = (u8)0; k = k + 1u; }
  h->tmp_len = (u64)rlen;
  if (taut) { return 0u; }
  return ul_in_c ? 2u : 1u;
}

bool kissat_bve_flush_units_while_connected(FullHdr *h, bool has_heap) {
  u64 prop0 = h->propagated;
  if (prop0 >= h->trail_end) { return h->inconsistent == 0ULL; }
  if (!kissat_dense_propagate(h)) { return false; }
  u32 *trl = (u32 *)h->trail;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u32 *scr = (u32 *)h->scratch_buf;
  u64 cv = h->cur_vars;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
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
        if (has_heap && h->scratch_cap >= 2048ULL) {
          u32 ot = w0 & PW_LIT_MASK;
          u32 ov = ot >> 1;
          if ((u64)ov < cv && (fl[ov] & FL_ACTIVE) != 0u &&
              (fl[ov] & FL_ELIM) == 0u && vals[(u64)ov << 1] == (i8)0) {
            scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], ov);
          }
        }
        continue;
      }
      if (p >= end) { break; }
      u32 cr = wstk[p];
      p = p + 1ULL;
      u32 hdr = ar[cr];
      if ((hdr & PH_GARB) == 0u) {
        kissat_dec_clause_count(h, hdr);
        u32 sz = ar[(u64)cr + 2ULL];
        ar[cr] = hdr | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
        u32 k = 0u;
        while (k < sz) {
          u32 lk = ar[(u64)cr + 3ULL + (u64)k];
          if (lk != unit) {
            u32 uv = lk >> 1;
            if ((u64)uv < cv && (fl[uv] & FL_ACTIVE) != 0u &&
                (fl[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
              if ((hdr & PH_RED) == 0u) { fl[uv] = fl[uv] | FL_ELIM_C; }
              if (has_heap && h->scratch_cap >= 2048ULL) {
                scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], uv);
              }
            }
          }
          k = k + 1u;
        }
      }
    }
    if (q != end) {
      u64 z = q;
      while (z < end) { wstk[z] = 0xFFFFFFFFu; z = z + 1ULL; }
      wvec[((u64)unit << 1) + 1ULL] = (u32)(q - off);
      h->wusable = h->wusable + (end - q);
      if (h->ant_sz == 1ULL) {
        u32 *occ = (u32 *)h->work_stk2;
        occ[unit] = (u32)(q - off);
      }
    }
  }
  return h->inconsistent == 0ULL;
}

u32 kissat_bve_collect_occurrences(FullHdr *h, u32 lit, u32 *out, u32 cap) {
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *occ = (u32 *)h->work_stk2;
  u64 cv = h->cur_vars;
  u32 bv = lit >> 1;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
  u64 off = (u64)wvec[(u64)lit << 1];
  u64 end = off + (u64)wvec[((u64)lit << 1) + 1ULL];
  u64 p = off;
  u64 q = off;
  u32 cnt = 0u;
  u32 rem_cnt = 0u;
  bool failed = false;
  while (p < end) {
    u32 w0 = wstk[p];
    p = p + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 ot = w0 & PW_LIT_MASK;
      if (vals[ot] > (i8)0) {
        u32 old_ot = wvec[((u64)ot << 1) + 1ULL];
        kissat_remove_binary_watch(h, ot, lit);
        if (h->ant_sz == 1ULL && wvec[((u64)ot << 1) + 1ULL] < old_ot && occ[ot] > 0u) {
          occ[ot] = occ[ot] - 1u;
        }
        rem_cnt = rem_cnt + 1u;
        if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
        u32 ov = ot >> 1;
        if ((u64)ov < cv && ov != bv && (fl[ov] & FL_ACTIVE) != 0u &&
            (fl[ov] & FL_ELIM) == 0u && vals[(u64)ov << 1] == (i8)0) {
          fl[ov] = fl[ov] | FL_ELIM_C;
          if (h->scratch_cap >= 2048ULL) {
            scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], ov);
          }
        }
        continue;
      }
      wstk[q] = w0;
      q = q + 1ULL;
      if (cnt >= cap) { failed = true; break; }
      out[cnt] = w0;
      cnt = cnt + 1u;
      continue;
    }
    if (p >= end) { break; }
    u32 cr = wstk[p];
    p = p + 1ULL;
    if ((ar[cr] & (PH_GARB | PH_RED)) != 0u) { rem_cnt = rem_cnt + 1u; continue; }
    wstk[q] = w0;
    wstk[q + 1ULL] = cr;
    q = q + 2ULL;
    if (ar[(u64)cr + 2ULL] > 100u || cnt >= cap) { failed = true; break; }
    out[cnt] = cr;
    cnt = cnt + 1u;
  }
  while (p < end) { wstk[q] = wstk[p]; q = q + 1ULL; p = p + 1ULL; }
  if (q != end) {
    u64 z = q;
    while (z < end) { wstk[z] = 0xFFFFFFFFu; z = z + 1ULL; }
    wvec[((u64)lit << 1) + 1ULL] = (u32)(q - off);
    h->wusable = h->wusable + (end - q);
    if (h->ant_sz == 1ULL) {
      occ[lit] = (occ[lit] > rem_cnt) ? (occ[lit] - rem_cnt) : 0u;
    }
  }
  if (failed) { return 0xFFFFFFFFu; }
  return cnt;
}

bool kissat_bve_weaken_clauses(FullHdr *h, u32 blk_lit, u32 off, u32 cnt) {
  u32 *scr = (u32 *)h->scratch_buf; u32 *ar = (u32 *)h->arena;
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values; u64 cv = h->cur_vars;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
  u32 bv = blk_lit >> 1;
  u32 i = 0u;
  while (i < cnt) {
    u32 w = scr[off + i];
    if ((w & PW_BIN_FLAG) != 0u) {
      u32 ot = w & PW_LIT_MASK;
      if (!kissat_weaken_binary(h, blk_lit, ot)) { return false; }
      u32 *wvec = (u32 *)h->watch_vec;
      u32 old_b = wvec[((u64)blk_lit << 1) + 1ULL];
      u32 old_o = wvec[((u64)ot << 1) + 1ULL];
      kissat_delete_binary(h, blk_lit, ot);
      if (h->ant_sz == 1ULL) {
        u32 *occ = (u32 *)h->work_stk2;
        u32 new_b = wvec[((u64)blk_lit << 1) + 1ULL];
        if (new_b < old_b) {
          u32 db = old_b - new_b;
          occ[blk_lit] = (occ[blk_lit] > db) ? (occ[blk_lit] - db) : 0u;
        }
        if (ot != blk_lit) {
          u32 new_o = wvec[((u64)ot << 1) + 1ULL];
          if (new_o < old_o) {
            u32 d_o = old_o - new_o;
            occ[ot] = (occ[ot] > d_o) ? (occ[ot] - d_o) : 0u;
          }
        }
      }
      u32 ov = ot >> 1;
      if ((u64)ov < cv && ov != bv &&
          (fl[ov] & FL_ACTIVE) != 0u && (fl[ov] & FL_ELIM) == 0u && vals[(u64)ov << 1] == (i8)0) {
        fl[ov] = fl[ov] | FL_ELIM_C;
        scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], ov);
      }
    } else {
      u32 whdr__ = ar[w];
      if ((whdr__ & PH_GARB) == 0u) {
        if (!kissat_weaken_clause(h, blk_lit, w)) { return false; }
        kissat_dec_clause_count(h, whdr__);
        u32 sz = ar[(u64)w + 2ULL];
        ar[w] = whdr__ | PH_GARB; h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
        u32 j = 0u;
        while (j < sz) {
          u32 lk = ar[(u64)w + 3ULL + (u64)j];
          u32 uv = lk >> 1;
          if ((u64)uv < cv && uv != bv && (fl[uv] & FL_ACTIVE) != 0u &&
              (fl[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
            fl[uv] = fl[uv] | FL_ELIM_C;
            scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], uv);
          }
          j = j + 1u;
        }
      }
    }
    i = i + 1u;
  }
  return true;
}

u64 kissat_bve_commit_resolvents(FullHdr *h, u64 r_off, u64 r_end) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *tmp = (u32 *)h->tmp_lits;
  i8 *vals = (i8 *)h->values;
  u64 cv = h->cur_vars;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
  u64 p = r_off;
  while (p < r_end) {
    u32 sz = scr[p]; p = p + 1ULL;
    bool sat = false;
    u32 nsz = 0u;
    u32 k = 0u;
    while (k < sz) {
      u32 lk = scr[p + (u64)k];
      i8 lv = vals[lk];
      if (lv > (i8)0) { sat = true; break; }
      if (lv == (i8)0) { tmp[nsz] = lk; nsz = nsz + 1u; }
      k = k + 1u;
    }
    p = p + (u64)sz;
    if (sat) { continue; }
    if (nsz == 0u) { h->inconsistent = 1ULL; return 20ULL; }
    if (nsz == 1u) { if (!kissat_assign_unit(h, tmp[0])) { return 20ULL; } }
    else if (nsz == 2u) {
      u32 l0 = tmp[0]; u32 l1 = tmp[1];
      u32 *wvec = (u32 *)h->watch_vec;
      u32 old0 = wvec[((u64)l0 << 1) + 1ULL];
      u32 old1 = wvec[((u64)l1 << 1) + 1ULL];
      u64 br = kissat_new_binary_clause(h, l0, l1);
      if (br == 20ULL) { return 20ULL; }
      if (br == 2ULL) { return 2ULL; }
      if (h->ant_sz == 1ULL) {
        u32 *occ = (u32 *)h->work_stk2;
        u32 new0 = wvec[((u64)l0 << 1) + 1ULL];
        if (new0 > old0) { occ[l0] = occ[l0] + (new0 - old0); }
        if (l1 != l0) {
          u32 new1 = wvec[((u64)l1 << 1) + 1ULL];
          if (new1 > old1) { occ[l1] = occ[l1] + (new1 - old1); }
        }
      }
      u32 v0 = l0 >> 1; u32 v1 = l1 >> 1;
      kissat_elim_heap_update(h, (u64)scr[hidx], v0);
      kissat_elim_heap_update(h, (u64)scr[hidx], v1);
    } else {
      u64 cr = kissat_allocate_clause(h, nsz, 0u, false);
      if (cr == 0xFFFFFFFFULL) { h->oom = 1ULL; return 2ULL; }
      u32 *ar = (u32 *)h->arena;
      ar[cr] = ar[cr] | PH_SUBSUME;
      k = 0u;
      while (k < nsz) {
        u32 lk = tmp[k];
        ar[cr + 3ULL + (u64)k] = lk;
        u32 vk = lk >> 1;
        if ((u64)vk < cv) {
          kissat_mark_added_literal(h, lk);
        }
        k = k + 1u;
      }
      k = 0u;
      while (k < nsz) {
        u32 lk = ar[cr + 3ULL + (u64)k];
        if (!kissat_push_watch(h, lk, nsz & PW_LIT_MASK, (u32)cr, 2u)) {
          ar[cr] = ar[cr] | PH_GARB;
          h->arena_garbage = h->arena_garbage + 3ULL + (u64)nsz;
          h->oom = 1ULL; return 2ULL;
        }
        if (h->ant_sz == 1ULL) {
          u32 *occ = (u32 *)h->work_stk2;
          occ[lk] = occ[lk] + 1u;
        }
        k = k + 1u;
      }
      h->num_irred = h->num_irred + 1ULL;
      k = 0u;
      while (k < nsz) {
        kissat_elim_heap_update(h, (u64)scr[hidx], ar[cr + 3ULL + (u64)k] >> 1);
        k = k + 1u;
      }
    }
  }
  return 1ULL;
}

u64 kissat_bve_extend_need(FullHdr *h, u32 off, u32 cnt) {
  u32 *scr = (u32 *)h->scratch_buf; u32 *ar = (u32 *)h->arena;
  u64 need = 0ULL; u32 i = 0u;
  while (i < cnt) {
    u32 w = scr[off + i];
    if ((w & PW_BIN_FLAG) != 0u) { need = need + 2ULL; }
    else { need = need + (u64)ar[(u64)w + 2ULL] + 1ULL; }
    i = i + 1u;
  }
  return need;
}

bool kissat_bve_weaken_unit(FullHdr *h, u32 blk_lit, u32 off, u32 cnt) {
  if (cnt == 0u) { return true; }
  if (h->extend_len >= h->extend_cap) { return false; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *ar = (u32 *)h->arena;
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values; u64 cv = h->cur_vars;
  u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
  u32 bv = blk_lit >> 1;
  u32 i = 0u;
  while (i < cnt) {
    u32 w = scr[off + i];
    if ((w & PW_BIN_FLAG) != 0u) {
      u32 ot = w & PW_LIT_MASK;
      u32 *wvec = (u32 *)h->watch_vec;
      u32 old_b = wvec[((u64)blk_lit << 1) + 1ULL];
      u32 old_o = wvec[((u64)ot << 1) + 1ULL];
      kissat_delete_binary(h, blk_lit, ot);
      if (h->ant_sz == 1ULL) {
        u32 *occ = (u32 *)h->work_stk2;
        u32 new_b = wvec[((u64)blk_lit << 1) + 1ULL];
        if (new_b < old_b) {
          u32 db = old_b - new_b;
          occ[blk_lit] = (occ[blk_lit] > db) ? (occ[blk_lit] - db) : 0u;
        }
        if (ot != blk_lit) {
          u32 new_o = wvec[((u64)ot << 1) + 1ULL];
          if (new_o < old_o) {
            u32 d_o = old_o - new_o;
            occ[ot] = (occ[ot] > d_o) ? (occ[ot] - d_o) : 0u;
          }
        }
      }
      u32 ov = ot >> 1;
      if ((u64)ov < cv && ov != bv &&
          (fl[ov] & FL_ACTIVE) != 0u && (fl[ov] & FL_ELIM) == 0u && vals[(u64)ov << 1] == (i8)0) {
        fl[ov] = fl[ov] | FL_ELIM_C;
        scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], ov);
      }
    } else {
      u32 whdr__ = ar[w];
      if ((whdr__ & PH_GARB) == 0u) {
        kissat_dec_clause_count(h, whdr__);
        u32 sz = ar[(u64)w + 2ULL];
        ar[w] = whdr__ | PH_GARB;
        h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
        u32 j = 0u;
        while (j < sz) {
          u32 lk = ar[(u64)w + 3ULL + (u64)j];
          u32 uv = lk >> 1;
          if ((u64)uv < cv && uv != bv && (fl[uv] & FL_ACTIVE) != 0u &&
              (fl[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
            fl[uv] = fl[uv] | FL_ELIM_C;
            scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], uv);
          }
          j = j + 1u;
        }
      }
    }
    i = i + 1u;
  }
  u32 *ext = (u32 *)h->extend_stk;
  u64 p = h->extend_len;
  ext[p] = (blk_lit & PW_LIT_MASK) | EXT_BLK_FLAG;
  h->extend_len = p + 1ULL;
  return true;
}

u64 kissat_eliminate_variable(FullHdr *h, u32 v) {
  u64 scap = h->scratch_cap;
  if (scap < 2048ULL) { return 1ULL; }
  bool use_m8 = (scap >= FID_K6_MIN_SCR);
  u32 occ_lim = use_m8 ? M8_OCC_LIM : 512u;
  u32 neg_off = use_m8 ? M8_NEG_OFF : 512u;
  u32 pos_mask = use_m8 ? M8_POS_MASK : 1024u;
  u32 neg_mask = use_m8 ? M8_NEG_MASK : 1040u;
  u32 gf_idx = use_m8 ? M8_GF_IDX : 1056u;
  u32 rg_idx = use_m8 ? M8_RG_IDX : 1057u;
  u64 r_off = use_m8 ? (u64)M8_RES_OFF : 1088ULL;
  u32 *scr = (u32 *)h->scratch_buf;
  i8 *vals = (i8 *)h->values;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 *wvec = (u32 *)h->watch_vec;
  u64 cv2 = h->cur_vars << 1;
  u64 acap = h->arena_cap;
  u64 wcap = h->wcap;
  u32 pl = v << 1;
  u32 nl = pl | 1u;
  u32 np = kissat_bve_collect_occurrences(h, pl, scr, occ_lim);
  u32 nn = kissat_bve_collect_occurrences(h, nl, scr + neg_off, occ_lim);
  if ((np == 0u && nn == 0xFFFFFFFFu) || (nn == 0u && np == 0xFFFFFFFFu)) {
    if (h->extend_len >= h->extend_cap) {
      h->oom = 1ULL;
      return 2ULL;
    }
    u32 pure_lit = (nn == 0u) ? pl : nl;
    u32 *ar = (u32 *)h->arena;
    u32 *wstk = (u32 *)h->watch_stk;
    u32 *fl = (u32 *)h->flags; u64 cv = h->cur_vars;
    u32 hidx = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
    u64 poff = (u64)wvec[(u64)pure_lit << 1];
    u64 psz = (u64)wvec[((u64)pure_lit << 1) + 1ULL];
    u64 pend = poff + psz;
    u64 p = poff;
    while (p < pend) {
      u32 w0 = wstk[p];
      p = p + 1ULL;
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        if (ot != pure_lit) {
          u32 old_ot = wvec[((u64)ot << 1) + 1ULL];
          kissat_remove_binary_watch(h, ot, pure_lit);
          if (h->ant_sz == 1ULL && wvec[((u64)ot << 1) + 1ULL] < old_ot) {
            u32 *occ = (u32 *)h->work_stk2;
            if (occ[ot] > 0u) { occ[ot] = occ[ot] - 1u; }
          }
          if (h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
          u32 ov = ot >> 1;
          if ((u64)ov < cv && ov != v && (fl[ov] & FL_ACTIVE) != 0u &&
              (fl[ov] & FL_ELIM) == 0u && vals[(u64)ov << 1] == (i8)0) {
            fl[ov] = fl[ov] | FL_ELIM_C;
            scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], ov);
          }
        }
      } else if (p < pend) {
        u32 cr = wstk[p];
        p = p + 1ULL;
        u32 crhdr__ = ar[cr];
        if ((crhdr__ & (PH_GARB | PH_RED)) == 0u) {
          kissat_dec_clause_count(h, crhdr__);
          u32 csz__ = ar[(u64)cr + 2ULL];
          ar[cr] = crhdr__ | PH_GARB;
          h->arena_garbage = h->arena_garbage + 3ULL + (u64)csz__;
          u32 jj = 0u;
          while (jj < csz__) {
            u32 uv = ar[(u64)cr + 3ULL + (u64)jj] >> 1;
            if ((u64)uv < cv && uv != v && (fl[uv] & FL_ACTIVE) != 0u &&
                (fl[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
              fl[uv] = fl[uv] | FL_ELIM_C;
              scr[hidx] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx], uv);
            }
            jj = jj + 1u;
          }
        }
      }
    }
    u64 k = poff;
    while (k < pend) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    wvec[((u64)pure_lit << 1) + 1ULL] = 0u;
    h->wusable = h->wusable + psz;
    if (h->ant_sz == 1ULL) {
      u32 *occ = (u32 *)h->work_stk2;
      occ[pure_lit] = 0u;
    }
    u32 *ext = (u32 *)h->extend_stk;
    u64 ep = h->extend_len;
    ext[ep] = (pure_lit & PW_LIT_MASK) | EXT_BLK_FLAG;
    h->extend_len = ep + 1ULL;
    kissat_deactivate_variable(h, v, FL_ELIM);
    h->bve_cnt = h->bve_cnt + 1ULL;
    return 1ULL;
  }
  if (np == 0xFFFFFFFFu || nn == 0xFFFFFFFFu) { return 1ULL; }
  if (np > 0u && nn > 0u && (u64)np + (u64)nn > 2000ULL) { return 1ULL; }
  bool push_pos = (np <= nn);
  u64 ext_need = 0ULL;
  if (np == 0u || nn == 0u) {
    ext_need = (np > 0u || nn > 0u) ? 1ULL : 0ULL;
  } else {
    ext_need = (push_pos ? kissat_bve_extend_need(h, 0u, np)
                         : kissat_bve_extend_need(h, neg_off, nn)) + 1ULL;
  }
  bool ext_ok = (h->extend_len <= h->extend_cap && ext_need <= h->extend_cap - h->extend_len);
  if (np == 0u || nn == 0u) {
    if (!ext_ok) {
      h->oom = 1ULL;
      return 2ULL;
    }
    if ((np > 0u && !kissat_bve_weaken_unit(h, pl, 0u, np)) ||
        (nn > 0u && !kissat_bve_weaken_unit(h, nl, neg_off, nn))) {
      h->oom = 1ULL;
      return 2ULL;
    }
    kissat_deactivate_variable(h, v, FL_ELIM);
    h->bve_cnt = h->bve_cnt + 1ULL;
    return 1ULL;
  }
  u64 rp = r_off;
  u64 r_cnt = 0ULL;
  u64 w_est = 0ULL;
  u64 lim_cls = (u64)np + (u64)nn + h->elim_bound;
  bool fit = true;
  if (fit) {
    bool swap_sides = (np > nn);
    if (use_m8) { kissat_find_gates_dir(h, v, np, nn, swap_sides); }
    else { scr[1056u] = 0u; scr[1057u] = 0u; }
    if (h->inconsistent != 0ULL) { return 20ULL; }
    if (vals[pl] != (i8)0) { return 1ULL; }
    bool gf = (scr[gf_idx] != 0u);
    bool rg = (scr[rg_idx] != 0u);
    u64 res_sz = h->res_sz;
    u64 resolved_cnt = 0ULL;
    u32 *ar_e = (u32 *)h->arena;
    u32 off0 = swap_sides ? neg_off : 0u;
    u32 n0 = swap_sides ? nn : np;
    u32 mask0 = swap_sides ? neg_mask : pos_mask;
    u32 lit0 = swap_sides ? nl : pl;
    u32 off1 = swap_sides ? 0u : neg_off;
    u32 n1 = swap_sides ? np : nn;
    u32 mask1 = swap_sides ? pos_mask : neg_mask;
    u32 lit1 = swap_sides ? pl : nl;
    u32 pass = 0u;
    u32 npasses = gf ? (rg ? 3u : 2u) : 1u;
    while (pass < npasses && fit) {
      bool flip = (gf && pass == 1u);
      u32 a_off = flip ? off1 : off0;
      u32 a_n = flip ? n1 : n0;
      u32 a_mask = flip ? mask1 : mask0;
      u32 a_lit = flip ? lit1 : lit0;
      u32 b_off = flip ? off0 : off1;
      u32 b_n = flip ? n0 : n1;
      u32 b_mask = flip ? mask0 : mask1;
      u32 i = 0u;
      while (i < a_n && fit) {
        bool ai = !gf || (((scr[a_mask + (i >> 5)] >> (i & 31u)) & 1u) != 0u);
        if (ai) {
          u32 c0 = scr[a_off + i];
          bool c0_sat = false;
          if ((c0 & PW_BIN_FLAG) != 0u) {
            if (vals[c0 & PW_LIT_MASK] > (i8)0) { c0_sat = true; }
          } else if ((ar_e[c0] & PH_GARB) != 0u) {
            c0_sat = true;
          } else {
            u32 csz0 = ar_e[(u64)c0 + 2ULL];
            u32 ck0 = 0u;
            while (ck0 < csz0) {
              u32 dl0 = ar_e[(u64)c0 + 3ULL + (u64)ck0];
              if (dl0 != a_lit && vals[dl0] > (i8)0) {
                u32 ch0 = ar_e[c0];
                kissat_dec_clause_count(h, ch0);
                ar_e[c0] = ch0 | PH_GARB;
                h->arena_garbage = h->arena_garbage + 3ULL + (u64)csz0;
                u32 *fl_e = (u32 *)h->flags; u64 cv_e = h->cur_vars;
                u32 hidx_e = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
                u32 qk0 = 0u;
                while (qk0 < csz0) {
                  u32 lkq = ar_e[(u64)c0 + 3ULL + (u64)qk0];
                  if (lkq != dl0) {
                    u32 uv = lkq >> 1;
                    if ((u64)uv < cv_e && (fl_e[uv] & FL_ACTIVE) != 0u &&
                        (fl_e[uv] & FL_ELIM) == 0u && vals[(u64)uv << 1] == (i8)0) {
                      if ((ch0 & PH_RED) == 0u) { fl_e[uv] = fl_e[uv] | FL_ELIM_C; }
                      scr[hidx_e] = (u32)kissat_elim_heap_push(h, (u64)scr[hidx_e], uv);
                    }
                  }
                  qk0 = qk0 + 1u;
                }
                c0_sat = true;
                break;
              }
              ck0 = ck0 + 1u;
            }
          }
          u32 j = 0u;
          while (j < b_n && fit && !c0_sat) {
            bool bj = true;
            if (gf) {
              bool mg = (((scr[b_mask + (j >> 5)] >> (j & 31u)) & 1u) != 0u);
              bj = (pass == 2u) ? mg : !mg;
            }
            if (bj) {
              u32 c1 = scr[b_off + j];
              bool c1_garb = ((c1 & PW_BIN_FLAG) == 0u && (ar_e[c1] & PH_GARB) != 0u);
              if (!c1_garb) {
                res_sz = res_sz + 1ULL;
                u32 gr = kissat_generate_resolvent_pair_lit(h, a_lit, c0, c1);
                if (gr != 0u) {
                  resolved_cnt = resolved_cnt + 1ULL;
                  if (resolved_cnt > lim_cls) {
                    fit = false;
                    break;
                  }
                  u64 rlen = h->tmp_len;
                  if (rlen == 0ULL) {
                    h->res_sz = res_sz;
                    h->inconsistent = 1ULL;
                    return 20ULL;
                  }
                  if (rlen == 1ULL) {
                    u32 ul = tmp[0];
                    if ((u64)ul < cv2) {
                      i8 uv = vals[ul];
                      if (uv < (i8)0) {
                        h->res_sz = res_sz;
                        h->inconsistent = 1ULL;
                        return 20ULL;
                      }
                      if (uv == (i8)0) { kissat_assign_at_level(h, ul, 0xFFFFFFFFu, 0u); }
                    }
                    if (gr == 2u) { c0_sat = true; break; }
                    j = j + 1u;
                    continue;
                  }
                  r_cnt = r_cnt + 1ULL;
                  if (rlen > 100ULL) {
                    fit = false;
                    break;
                  }
                  if (rp + 1ULL + rlen > scap) {
                    h->res_sz = res_sz;
                    h->oom = 1ULL;
                    return 2ULL;
                  }
                  scr[rp] = (u32)rlen;
                  u32 k = 0u;
                  while ((u64)k < rlen) {
                    u32 lk = tmp[k];
                    scr[rp + 1ULL + (u64)k] = lk;
                    w_est = w_est + 4ULL;
                    k = k + 1u;
                  }
                  rp = rp + 1ULL + rlen;
                }
              }
            }
            j = j + 1u;
          }
        }
        i = i + 1u;
      }
      pass = pass + 1u;
    }
    h->res_sz = res_sz;
  }
  if (fit) {
    if (!ext_ok) {
      h->oom = 1ULL;
      return 2ULL;
    }
    u64 ar_need = (rp - r_off) + (r_cnt * 2ULL) + 16ULL;
    u64 w_need = w_est + (r_cnt * 4ULL) + 16ULL;
    if (ar_need > acap - h->arena_len) {
      h->oom = 1ULL;
      return 2ULL;
    } else if (w_need > wcap - h->wlen) {
      if (h->wusable > 0ULL) { kissat_defrag_vectors(h); }
      if (w_need > wcap - h->wlen) {
        h->oom = 1ULL;
        return 2ULL;
      }
    }
  }
  if (fit) {
    u64 cr = kissat_bve_commit_resolvents(h, r_off, rp);
    if (cr != 1ULL) { return cr; }
    kissat_deactivate_variable(h, v, FL_ELIM);
    h->bve_cnt = h->bve_cnt + 1ULL;
    bool wok = false;
    if (push_pos) {
      wok = kissat_bve_weaken_clauses(h, pl, 0u, np) &&
            kissat_bve_weaken_unit(h, nl, neg_off, nn);
    } else {
      wok = kissat_bve_weaken_clauses(h, nl, neg_off, nn) &&
            kissat_bve_weaken_unit(h, pl, 0u, np);
    }
    if (!wok) {
      h->oom = 1ULL;
      return 2ULL;
    }
    return 1ULL;
  }
  return 1ULL;
}

u32 kissat_elim_heap_pop(FullHdr *h, u64 hlen) {
  u64 cv = h->cur_vars;
  u64 mv = h->max_vars;
  if (hlen == 0ULL || hlen > cv) { return 0xFFFFFFFFu; }
  u32 *hp = (u32 *)h->work_stk1;
  u32 top = hp[0];
  if ((u64)top < cv) { hp[mv + (u64)top] = 0xFFFFFFFFu; }
  u64 nlen = hlen - 1ULL;
  if (nlen > 0ULL) {
    u32 last = hp[nlen];
    hp[0] = last;
    if ((u64)last < cv) {
      hp[mv + (u64)last] = 0u;
      kissat_elim_heap_down(h, nlen, last);
    }
  }
  return ((u64)top < cv) ? top : 0xFFFFFFFFu;
}

u64 kissat_eliminate_variables(FullHdr *h, u64 res_lim) {
  u32 *fl = (u32 *)h->flags;
  i8 *vals = (i8 *)h->values;
  u32 *hp = (u32 *)h->work_stk1;
  u32 *nbrs = (u32 *)h->work_stk2;
  u64 mv = h->max_vars;
  u32 *mclr = (u32 *)h->min_clr;
  u64 cv0 = h->cur_vars;
  u64 ci = 0ULL;
  while (ci < cv0) { mclr[ci] = 0u; ci = ci + 1ULL; }
  if (h->scratch_cap >= FID_K6_MIN_SCR) { ((u32 *)h->scratch_buf)[FKH_INIT_CNT] = 1u; }
  h->res_sz = 0ULL;
  bool fwd_complete = (h->ant_sz != 0ULL);
  h->ant_sz = 0ULL;
  bool hit_lim = false;
  u64 hlen = 0ULL;
  u64 round = 0ULL;
  while (round < 2ULL && !hit_lim && h->res_sz <= res_lim && h->fuel > 0ULL &&
         h->oom == 0ULL && h->inconsistent == 0ULL) {
    if (round > 0ULL) {
      u64 saved_pt = h->fwd_sub_cnt;
      u64 fs = kissat_forward_subsume_during_elimination(h, res_lim);
      h->fwd_sub_cnt = saved_pt;
      if (fs == 20ULL || h->inconsistent != 0ULL) { return 20ULL; }
      if (h->oom != 0ULL) { break; }
      fwd_complete = (fs == 2ULL);
    }
    if (!kissat_bve_flush_units_while_connected(h, false)) { return 20ULL; }
    u64 cv = h->cur_vars;
    u64 i = 0ULL;
    while (i < cv) { hp[mv + i] = 0xFFFFFFFFu; i = i + 1ULL; }
    u64 nl = cv << 1;
    u32 *wvec_el = (u32 *)h->watch_vec;
    u32 *wstk_el = (u32 *)h->watch_stk;
    u64 li = 0ULL;
    while (li < nl) {
      u64 woff = (u64)wvec_el[li << 1];
      u64 wend = woff + (u64)wvec_el[(li << 1) + 1ULL];
      u64 wp = woff;
      u32 oc = 0u;
      while (wp < wend) {
        u32 w0 = wstk_el[wp];
        if ((w0 & PW_BIN_FLAG) != 0u) { wp = wp + 1ULL; }
        else { wp = wp + 2ULL; }
        oc = oc + 1u;
      }
      nbrs[li] = oc;
      li = li + 1ULL;
    }
    h->ant_sz = 1ULL;
    hlen = 0ULL;
    i = 0ULL;
    while (i < cv) {
      if ((fl[i] & (FL_ACTIVE | FL_ELIM_C)) == (FL_ACTIVE | FL_ELIM_C) &&
          vals[i << 1] == (i8)0) {
        hlen = kissat_elim_heap_push(h, hlen, (u32)i);
      }
      i = i + 1ULL;
    }
    u32 *scr_el = (u32 *)h->scratch_buf;
    u32 hidx_el = (h->scratch_cap >= FID_K6_MIN_SCR) ? 4133u : 1059u;
    if (h->scratch_cap >= 2048ULL) { scr_el[hidx_el] = (u32)hlen; }
    bool round_elim = false;
    while (hlen > 0ULL && h->fuel > 0ULL && h->oom == 0ULL && h->inconsistent == 0ULL) {
      if (h->res_sz > res_lim) { hit_lim = true; break; }
      u32 v = kissat_elim_heap_pop(h, hlen);
      hlen = hlen - 1ULL;
      if (h->scratch_cap >= 2048ULL) { scr_el[hidx_el] = (u32)hlen; }
      u64 cv1 = h->cur_vars;
      if (v == 0xFFFFFFFFu || (u64)v >= cv1) { continue; }
      if ((fl[v] & (FL_ACTIVE | FL_ELIM_C)) != (FL_ACTIVE | FL_ELIM_C) ||
          vals[(u64)v << 1] != (i8)0) { continue; }
      fl[v] = fl[v] & (~FL_ELIM_C);
      h->fuel = h->fuel - 1ULL;
      u64 b0 = h->bve_cnt;
      u64 st = kissat_eliminate_variable(h, v);
      if (h->scratch_cap >= 2048ULL) { hlen = (u64)scr_el[hidx_el]; }
      if (st == 20ULL || h->inconsistent != 0ULL) { h->ant_sz = 0ULL; return 20ULL; }
      if (st == 2ULL) { break; }
      if (!kissat_bve_flush_units_while_connected(h, true)) { h->ant_sz = 0ULL; return 20ULL; }
      if (h->scratch_cap >= 2048ULL) { hlen = (u64)scr_el[hidx_el]; }
      if (h->bve_cnt > b0) { round_elim = true; }
    }
    h->ant_sz = 0ULL;
    if (h->inconsistent == 0ULL) {
      kissat_flush_large_connected(h);
      kissat_dense_collect(h);
    }
    if (round_elim || hit_lim || h->res_sz > res_lim) { fwd_complete = false; }
    if (fwd_complete) { break; }
    round = round + 1ULL;
  }
  if (h->inconsistent == 0ULL) {
    u64 cvf = h->cur_vars;
    // -- local bugfix: keep !hit_lim && res_sz <= res_lim && hlen == 0 (preventing D5 blowup on
    // unfinished BVE passes), without !last_round_elim so completed 2-round passes advance bound.
    bool complete = (!hit_lim && h->res_sz <= res_lim && hlen == 0ULL &&
        h->oom == 0ULL && h->fuel > 0ULL);
    if (complete) {
      u64 cur_b = h->elim_bound;
      if (cur_b < 16ULL) {
        u64 next_b = (cur_b == 0ULL) ? 1ULL : (cur_b << 1);
        if (next_b > 16ULL) { next_b = 16ULL; }
        h->elim_bound = next_b;
        u64 k = 0ULL;
        while (k < cvf) { fl[k] = fl[k] | FL_ELIM_C; k = k + 1ULL; }
      }
    } else {
      u64 k = 0ULL;
      while (k < cvf) { fl[k] = fl[k] & (~FL_ELIM_C); k = k + 1ULL; }
    }
  }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}

bool kissat_has_elim_candidates(FullHdr *h) {
  u64 cv = h->cur_vars;
  u32 *fl = (u32 *)h->flags;
  u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & 1u) != 0u && (fl[v] & (8u | 16u)) != 0u) {
      return true;
    }
    v = v + 1ULL;
  }
  return false;
}

u64 kissat_eliminate(FullHdr *h, bool initial) {
  // -- local bugfix: (cyber-v2 P1 C36) exit before backtracking or bumping elim limits.
  if (!initial && !kissat_has_elim_candidates(h)) {
    return 1ULL;
  }
  u64 dticks = kissat_elim_delta_ticks(h, initial);
  if (!initial) {
    h->eliminations = h->eliminations + 1ULL;
  }
  if (!kissat_enter_dense_mode_extended(h, false)) {
    kissat_set_watermark(h, M6_WM_ELIM_TICKS, h->search_ticks);
    return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
  }
  u64 saved_pt = h->fwd_sub_cnt;
  u64 fbase = (dticks >= 10000000ULL) ? dticks : 10000000ULL;
  u64 fbud = fbase / 10ULL;
  u64 fs = kissat_forward_subsume_during_elimination(h, fbud);
  h->fwd_sub_cnt = saved_pt;
  if (fs == 20ULL) {
    kissat_resume_sparse_mode(h);
    return 20ULL;
  }
  u32 *tmk = (u32 *)h->tarjan_mark;
  u64 cv = h->cur_vars;
  u64 ti = 0ULL;
  while (ti < cv) { tmk[ti] = 0u; ti = ti + 1ULL; }
  u64 base_t = (dticks >= 10000000ULL) ? dticks : 10000000ULL;
  u64 res_lim = base_t / 10ULL;
  h->ant_sz = (fs == 2ULL) ? 1ULL : 0ULL;
  u64 res = kissat_eliminate_variables(h, res_lim);
  u64 rr = kissat_resume_sparse_mode(h);
  kissat_classify(h);
  if (!initial) {
    u64 nloge = f64u_to_u64(
      f64u_mul(0x407F400000000000ULL, kissat_nlogpown(h->eliminations, 2ULL)));
    u64 delta = kissat_scale_delta(h, nloge);
    h->elim_limit = h->conflicts + delta;
  }
  kissat_set_watermark(h, M6_WM_ELIM_TICKS, h->search_ticks);
  if (res == 20ULL || rr == 20ULL || h->inconsistent != 0ULL) { return 20ULL; }
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Eliminate
