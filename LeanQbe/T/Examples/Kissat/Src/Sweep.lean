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
# Kissat C0 Bounded SAT Sweeping (`Src/Sweep.lean`)

Mirrors upstream `kissat/src/sweep.c` (`20` live functions, DAG level `L4`):
- `kissat_sweep_add_cone` (R4: `kissat_sweep_add_cone`)
- `kissat_sweep_refine_signatures` (R4: `kissat_sweep_refine_signatures`)
- `kissat_sweep_randomize_phases` (R4: `kissat_sweep_randomize_phases`)
- `kissat_sweep_solve` (R4: `kissat_sweep_solve`)
- `kissat_sweep_flip_round` (R4: `kissat_sweep_flip_round`)
- `kissat_sweep_simulate` (R4: `kissat_sweep_simulate`)
- `kissat_sweep_rearm` (R4: `kissat_sweep_rearm`)
- `kissat_sweep_build_partition_table` (R4: `kissat_sweep_build_partition_table`)
- `kissat_sweep_extract_partition_table` (R4: `kissat_sweep_extract_partition_table`)
- `kissat_sweep_refine_partition` (R4: `kissat_sweep_refine_partition`)
- `kissat_sweep_backbone_units` (R4: `kissat_sweep_backbone_units`)
- `kissat_sweep_equivalence_classes` (R4: `kissat_sweep_equivalence_classes`)
- `kissat_sweep_substitute_arena` (R4: `kissat_sweep_substitute_arena`)
- `kissat_sweep_substitute_literal` (R4: `kissat_sweep_substitute_literal`)
- `kissat_sweep_dense_substitute` (R4: `kissat_sweep_dense_substitute`)
- `kissat_sweep_variable` (R4: `kissat_sweep_variable`)
- `kissat_sweep_candidate_sift` (R4: `kissat_sweep_candidate_sift`)
- `kissat_sweep_collect_candidates` (R4: `kissat_sweep_collect_candidates`)
- `kissat_sweep_variables` (R4: `kissat_sweep_variables`)
- `kissat_sweep` (R4: `kissat_sweep`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! sweep "
#include \"kissat_internal.h\"

extern u64 kitten_max_vars(u64 cap);
extern void kitten_init(FullHdr *h, u32 nv);
extern bool kitten_add_clause(FullHdr *h, u32 *lits, u32 sz);
extern u64 kitten_solve(FullHdr *h, u64 tick_lim);
extern bool kitten_flip_literal(FullHdr *h, u32 lit);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern void kitten_add_live_clause(FullHdr *h, u32 a, u32 b);
extern u32 kissat_congruence_find(u32 *repr, u32 l);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern u64 kissat_new_binary_clause(FullHdr *h, u32 a, u32 b);
extern bool kissat_dense_propagate(FullHdr *h);
extern u64 kissat_count_occurrences(FullHdr *h, u32 lit, u64 cap);

u64 kissat_sweep_add_cone(FullHdr *h, u32 root_v) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return 0ULL; }
  u32 max_orig = mv * 3u;
  u32 *gu = (u32 *)h->glue_used;
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u32 vlim = 256u << comp;
  u32 clim = 1024u << comp;
  u32 depth_lim = (comp > 0u) ? 3u : 2u;
  u32 *cone_v = (u32 *)h->work_stk1; u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena; i8 *vals = (i8 *)h->values; u32 *tmp = (u32 *)h->tmp_lits;
  u32 *fl = (u32 *)h->flags;
  u32 mv_c = (mv < vlim) ? mv : vlim;
  u32 mc_c = (max_orig < clim) ? max_orig : clim;
  kitten_init(h, mv_c);
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  k[25] = (root_v ^ 0x9E3779B9u) | 1u;
  u32 nv = 1u; u32 nc = 0u;
  cone_v[0] = root_v; tmk[root_v] = 1u;
  u32 qi = 0u; u32 depth = 0u; bool limit_reached = false;
  while (qi < nv && depth < depth_lim && !limit_reached && nc < mc_c) {
    u32 layer_start = qi; u32 layer_end = nv; depth = depth + 1u;
    while (qi < layer_end && !limit_reached && nc < mc_c) {
      u32 cv = cone_v[qi]; u32 cur_tmk = tmk[cv]; u32 map_c = cur_tmk - 1u;
      qi = qi + 1u;
      u32 pol = 0u;
      while (pol < 2u && !limit_reached && nc < mc_c) {
        u32 lit = (cv << 1) | pol;
        u64 off = (u64)wvec[(u64)lit << 1];
        u64 end = off + (u64)wvec[((u64)lit << 1) + 1ULL];
        u64 p = off;
        while (p < end && !limit_reached && nc < mc_c) {
          u32 w0 = wstk[p]; p = p + 1ULL;
          if ((w0 & PW_BIN_FLAG) != 0u) {
            u32 ot = w0 & PW_LIT_MASK; u32 ov = ot >> 1;
            if ((u64)ov >= h->cur_vars || (fl[ov] & FL_ACTIVE) == 0u) { continue; }
            i8 ovv = vals[ot];
            if (ovv > (i8)0) { continue; }
            if (ov == cv) {
              if (ot == lit) {
                tmp[0] = (map_c << 1) | pol;
                if (kitten_add_clause(h, tmp, 1u)) {
                  nc = nc + 1u;
                  if (k[K6H_INCONS] != 0u) { limit_reached = true; }
                } else { limit_reached = true; }
              }
              continue;
            }
            if (ovv < (i8)0) {
              tmp[0] = (map_c << 1) | pol;
              if (kitten_add_clause(h, tmp, 1u)) {
                nc = nc + 1u;
                if (k[K6H_INCONS] != 0u) { limit_reached = true; }
              } else { limit_reached = true; }
              continue;
            }
            if (tmk[ov] != 0u && tmk[ov] - 1u < layer_start) { continue; }
            u32 saved_nv = nv;
            if (tmk[ov] == 0u) {
              if (nv >= mv_c) { limit_reached = true; break; }
              cone_v[nv] = ov; nv = nv + 1u; tmk[ov] = nv;
            }
            tmp[0] = (map_c << 1) | pol;
            tmp[1] = ((tmk[ov] - 1u) << 1) | (ot & 1u);
            if (kitten_add_clause(h, tmp, 2u)) {
              nc = nc + 1u;
              if (k[K6H_INCONS] != 0u || nv >= mv_c) { limit_reached = true; }
            } else {
              while (nv > saved_nv) { nv = nv - 1u; tmk[cone_v[nv]] = 0u; }
              limit_reached = true;
            }
          } else {
            if (p >= end) { break; }
            u32 cr = wstk[p]; p = p + 1ULL;
            if ((u64)cr + 3ULL > h->arena_len) { continue; }
            u32 sz = ar[(u64)cr + 2ULL];
            if ((ar[cr] & (PH_GARB | PH_RED)) != 0u || sz < 3u ||
                (u64)cr + 3ULL + (u64)sz > h->arena_len) { continue; }
            u32 saved_nv = nv; bool drop = false; u32 cnt = 0u; u32 idx = 0u;
            while (idx < sz) {
              u32 l = ar[(u64)cr + 3ULL + (u64)idx];
              i8 lv_val = vals[l];
              if (lv_val > (i8)0) { drop = true; break; }
              if (lv_val == (i8)0) {
                u32 lv = l >> 1;
                if ((fl[lv] & FL_ACTIVE) == 0u) { drop = true; break; }
                u32 ltm = tmk[lv];
                if ((ltm != 0u && ltm < cur_tmk) || (lv == cv && (l & 1u) < pol)) {
                  drop = true; break;
                }
                if (ltm == 0u) {
                  if (nv >= mv_c) { limit_reached = true; drop = true; break; }
                  cone_v[nv] = lv; nv = nv + 1u; tmk[lv] = nv;
                }
                tmp[cnt] = ((tmk[lv] - 1u) << 1) | (l & 1u); cnt = cnt + 1u;
              }
              idx = idx + 1u;
            }
            if (drop) {
              while (nv > saved_nv) { nv = nv - 1u; tmk[cone_v[nv]] = 0u; }
              continue;
            }
            if (kitten_add_clause(h, tmp, cnt)) {
              nc = nc + 1u;
              if (k[K6H_INCONS] != 0u || nv >= mv_c) { limit_reached = true; }
            } else {
              while (nv > saved_nv) { nv = nv - 1u; tmk[cone_v[nv]] = 0u; }
              limit_reached = true;
            }
          }
        }
        pol = pol + 1u;
      }
    }
  }
  u32 te = k[K6H_TRL_END];
  k[K6H_NV] = nv;
  k[K6H_UNASS] = (te <= nv) ? (nv - te) : 0u;
  if (nv > 0u) {
    u32 kmv = k[K6H_MAX_V];
    u32 *qnext = k + (32u + 3u * kmv);
    k[K6H_QLAST] = nv - 1u; k[K6H_QSEARCH] = nv - 1u;
    k[K6H_QSTAMP] = nv; qnext[nv - 1u] = 0xFFFFFFFFu;
  }
  return (u64)nv | ((u64)nc << 16);
}

void kissat_sweep_refine_signatures(FullHdr *h, u32 nv, u32 bit_idx) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return; }
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 kmv = k[K6H_MAX_V];
  u8 *vals = (u8 *)(k + (32u + 10u * kmv));
  u64 mask = 1ULL << (u64)(bit_idx & 63u); u32 i = 0u;
  while (i < nv) {
    u32 gv = cone_v[i];
    if (vals[i << 1] == (u8)1) { sig[gv] = sig[gv] | mask; }
    else { sig[gv] = sig[gv] & (~mask); }
    i = i + 1u;
  }
}

void kissat_sweep_randomize_phases(FullHdr *h, u32 nv) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 kmv = k[K6H_MAX_V];
  u32 *flags = k + (32u + 6u * kmv);
  u32 rs = k[25]; if (rs == 0u) { rs = 0x9E3779B9u; }
  rs = rs ^ (rs << 13); rs = rs ^ (rs >> 17); rs = rs ^ (rs << 5);
  u64 rbits = (u64)rs;
  u32 i = 0u;
  while (i < nv) {
    if ((i & 31u) == 0u && i > 0u) {
      rs = rs ^ (rs << 13); rs = rs ^ (rs >> 17); rs = rs ^ (rs << 5);
      rbits = (u64)rs;
    }
    u32 fl = flags[i];
    flags[i] = (fl & (~1u)) | ((u32)rbits & 1u);
    rbits = rbits >> 1; i = i + 1u;
  }
  k[25] = rs;
  k[K6H_PHASE] = k[K6H_PHASE] ^ 1u;
}

u64 kissat_sweep_solve(FullHdr *h, u32 nv, u64 tick_lim) {
  kissat_sweep_randomize_phases(h, nv);
  return kitten_solve(h, tick_lim);
}

u32 kissat_sweep_flip_round(FullHdr *h, u32 nv) {
  if (nv == 0u) { return 0u; }
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 kmv = k[K6H_MAX_V];
  u8 *vals = (u8 *)(k + (32u + 10u * kmv));
  u32 rs = k[25]; if (rs == 0u) { rs = 0x9E3779B9u; }
  rs = rs ^ (rs << 13); rs = rs ^ (rs >> 17); rs = rs ^ (rs << 5);
  u32 start = rs % nv;
  rs = rs ^ (rs << 13); rs = rs ^ (rs >> 17); rs = rs ^ (rs << 5);
  u64 rbits = (u64)rs;
  u32 flipped = 0u; u32 step = 0u;
  while (step < nv) {
    if ((step & 31u) == 0u && step > 0u) {
      rs = rs ^ (rs << 13); rs = rs ^ (rs >> 17); rs = rs ^ (rs << 5);
      rbits = (u64)rs;
    }
    if ((rbits & 1ULL) != 0ULL) {
      u32 v = start + step;
      if (v >= nv) { v = v - nv; }
      u32 lit = (vals[v << 1] == (u8)1) ? (v << 1) : ((v << 1) | 1u);
      if (kitten_flip_literal(h, lit)) { flipped = flipped + 1u; }
    }
    rbits = rbits >> 1; step = step + 1u;
  }
  k[25] = rs;
  return flipped;
}

u32 kissat_sweep_simulate(FullHdr *h, u32 nv, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 i = 0u; while (i < nv) { sig[cone_v[i]] = 0ULL; i = i + 1u; }
  k[K6H_NASSUMP] = 0u;
  u64 st0 = kissat_sweep_solve(h, nv, tick_lim);
  if (st0 == 20ULL) { return 0xFFFFFFFFu; }
  if (st0 != 10ULL) { return 0u; }
  kissat_sweep_refine_signatures(h, nv, 0u);
  return 1u;
}

void kissat_sweep_rearm(FullHdr *h, u32 v) {
  u64 cv = h->cur_vars;
  if ((u64)v >= cv) { return; }
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena; u32 *fl = (u32 *)h->flags;
  u32 pol = 0u;
  while (pol < 2u) {
    u32 lit = (v << 1) | pol;
    u64 off = (u64)wvec[(u64)lit << 1]; u64 end = off + (u64)wvec[((u64)lit << 1) + 1ULL];
    u64 p = off; u64 lim = 0ULL;
    while (p < end && lim < 128ULL) {
      u32 w0 = wstk[p]; p = p + 1ULL; lim = lim + 1ULL;
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ov = (w0 & PW_LIT_MASK) >> 1;
        if ((u64)ov < cv && ov != v && (fl[ov] & FL_ACTIVE) != 0u) {
          fl[ov] = fl[ov] | FL_SWEEP;
        }
        continue;
      }
      if (p >= end) { break; }
      u32 cr = wstk[p]; p = p + 1ULL; u32 sz = ar[(u64)cr + 2ULL];
      if ((ar[cr] & (PH_GARB | PH_RED)) != 0u || sz > 16u) { continue; }
      u32 i = 0u;
      while (i < sz) {
        u32 lv = ar[(u64)cr + 3ULL + (u64)i] >> 1;
        if ((u64)lv < cv && lv != v && (fl[lv] & FL_ACTIVE) != 0u) {
          fl[lv] = fl[lv] | FL_SWEEP;
        }
        i = i + 1u;
      }
    }
    pol = pol + 1u;
  }
}

void kissat_sweep_build_partition_table(FullHdr *h, u32 nv, u64 smask) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *pht_next = scr + PHT_NEXT; u32 *pht_merged = scr + (PHT_NEXT + mv);
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  i8 *vals_m = (i8 *)h->values;
  u32 b = 0u;
  while (b < PHT_SZ) { scr[PHT_HEAD + b] = 0xFFFFFFFFu; b = b + 1u; }
  u32 i = 0u;
  while (i < nv) {
    u32 gv = cone_v[i];
    if (pht_merged[i] == 0u && vals_m[gv << 1] == (i8)0) {
      u64 raw = sig[gv] & smask;
      u64 key = ((raw & 1ULL) != 0ULL) ? (raw ^ smask) : raw;
      u32 hidx = (u32)((key ^ (key >> 17) ^ (key >> 34) ^ (key >> 51)) & (u64)PHT_MASK);
      pht_next[i] = scr[PHT_HEAD + hidx];
      scr[PHT_HEAD + hidx] = i;
    } else {
      pht_next[i] = 0xFFFFFFFFu;
    }
    i = i + 1u;
  }
}

u32 kissat_sweep_extract_partition_table(FullHdr *h, u32 nv, u64 smask) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *scr = (u32 *)h->scratch_buf; u32 *pht_next = scr + PHT_NEXT;
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  u32 *heads = (u32 *)h->shrink_stk; u32 *pols = (u32 *)h->min_clr;
  u32 ncls = 0u; u32 b = 0u;
  while (b < PHT_SZ) {
    u32 guard = nv;
    while (scr[PHT_HEAD + b] < nv && guard > 0u) {
      guard = guard - 1u;
      u32 h0 = scr[PHT_HEAD + b]; scr[PHT_HEAD + b] = 0xFFFFFFFFu;
      u32 keep_tail = 0xFFFFFFFFu; u32 cls_tail = h0; u32 csz = 1u;
      pols[h0] = 0u; u64 s0 = sig[cone_v[h0]] & smask;
      u32 y = pht_next[h0]; u32 inner_g = nv;
      while (y < nv && inner_g > 0u) {
        inner_g = inner_g - 1u;
        u32 ny = pht_next[y];
        u64 xr = (sig[cone_v[y]] ^ s0) & smask;
        if (xr == 0ULL || xr == smask) {
          pols[y] = (xr == 0ULL) ? 0u : 1u;
          pht_next[cls_tail] = y; cls_tail = y; csz = csz + 1u;
        } else {
          if (keep_tail == 0xFFFFFFFFu) { scr[PHT_HEAD + b] = y; }
          else { pht_next[keep_tail] = y; }
          keep_tail = y;
        }
        y = ny;
      }
      pht_next[cls_tail] = 0xFFFFFFFFu;
      if (keep_tail < nv) { pht_next[keep_tail] = 0xFFFFFFFFu; }
      if (csz >= 2u && (u64)ncls < h->max_vars) { heads[ncls] = h0; ncls = ncls + 1u; }
    }
    b = b + 1u;
  }
  return ncls;
}

u32 kissat_sweep_refine_partition(FullHdr *h, u32 nv, u32 ncls) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *scr = (u32 *)h->scratch_buf; u32 *pht_next = scr + PHT_NEXT;
  u32 *pht_merged = scr + (PHT_NEXT + mv);
  u32 *k = scr + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u8 *kvals = (u8 *)(k + (32u + 10u * kmv));
  u32 *cone_v = (u32 *)h->work_stk1; i8 *vals_m = (i8 *)h->values;
  u32 *heads = (u32 *)h->shrink_stk; u32 *pols = (u32 *)h->min_clr;
  u32 *nheads = (u32 *)h->wsort; u32 new_n = 0u; u32 ci = 0u;
  while (ci < ncls) {
    u32 x = heads[ci];
    u32 ph = 0xFFFFFFFFu; u32 pt = 0xFFFFFFFFu; u32 pc = 0u;
    u32 nh = 0xFFFFFFFFu; u32 nt = 0xFFFFFFFFu; u32 nc = 0u;
    u32 g = nv;
    while (x < nv && g > 0u) {
      g = g - 1u;
      u32 nx = pht_next[x];
      if (pht_merged[x] == 0u && vals_m[cone_v[x] << 1] == (i8)0) {
        u8 kv = kvals[(x << 1) | (pols[x] & 1u)];
        if (kv == (u8)1) {
          if (pt == 0xFFFFFFFFu) { ph = x; } else { pht_next[pt] = x; }
          pt = x; pc = pc + 1u;
        } else if (kv == (u8)2) {
          if (nt == 0xFFFFFFFFu) { nh = x; } else { pht_next[nt] = x; }
          nt = x; nc = nc + 1u;
        }
      }
      x = nx;
    }
    if (pt < nv) { pht_next[pt] = 0xFFFFFFFFu; }
    if (nt < nv) { pht_next[nt] = 0xFFFFFFFFu; }
    if (pc >= 2u && (u64)new_n < h->max_vars) { nheads[new_n] = ph; new_n = new_n + 1u; }
    if (nc >= 2u && (u64)new_n < h->max_vars) { nheads[new_n] = nh; new_n = new_n + 1u; }
    ci = ci + 1u;
  }
  ci = 0u; while (ci < new_n) { heads[ci] = nheads[ci]; ci = ci + 1u; }
  return new_n;
}

u64 kissat_sweep_backbone_units(FullHdr *h, u32 nv, u32 rbit_in, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return (u64)rbit_in; }
  u32 *scr = (u32 *)h->scratch_buf; u32 *pht_merged = scr + (PHT_NEXT + mv);
  u32 *k = scr + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u32 *assump = k + (32u + 9u * kmv);
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  i8 *vals = (i8 *)h->values; u32 *fl = (u32 *)h->flags;
  u32 i = 0u; while (i < nv) { pht_merged[i] = 0u; i = i + 1u; }
  u32 rbit = rbit_in;
  u64 smask = (rbit >= 64u) ? 0xFFFFFFFFFFFFFFFFULL : ((1ULL << rbit) - 1ULL);
  if (k[K6H_STATUS] == 10u && (u64)k[K6H_TICKS] < tick_lim && h->fuel > 0ULL) {
    u32 bflip = 0u;
    i = 0u;
    while (i < nv && (u64)k[K6H_TICKS] < tick_lim) {
      u32 gv = cone_v[i];
      if ((fl[gv] & FL_ACTIVE) != 0u && vals[gv << 1] == (i8)0) {
        u64 s0 = sig[gv] & smask;
        if (s0 == 0ULL || s0 == smask) {
          u32 wf = (s0 == 0ULL) ? 0u : 1u;
          if (kitten_flip_literal(h, ((i << 1) | wf) ^ 1u)) { bflip = bflip + 1u; }
        }
      }
      i = i + 1u;
    }
    if (bflip > 0u && rbit < 64u) {
      kissat_sweep_refine_signatures(h, nv, rbit);
      smask = smask | (1ULL << rbit); rbit = rbit + 1u;
    }
  }
  i = 0u;
  while (i < nv && h->inconsistent == 0ULL && h->fuel > 0ULL && (u64)k[K6H_TICKS] < tick_lim) {
    u32 gv = cone_v[i];
    if ((fl[gv] & FL_ACTIVE) == 0u || vals[gv << 1] != (i8)0) {
      pht_merged[i] = 1u; i = i + 1u; continue;
    }
    u64 s0 = sig[gv] & smask;
    if (s0 == 0ULL || s0 == smask) {
      u32 wf = (s0 == 0ULL) ? 0u : 1u;
      u32 test_lit = (i << 1) | wf;
      if (kitten_flip_literal(h, test_lit ^ 1u)) {
        if (rbit < 64u) {
          kissat_sweep_refine_signatures(h, nv, rbit);
          smask = smask | (1ULL << rbit); rbit = rbit + 1u;
        }
      } else {
        u64 rem = tick_lim - (u64)k[K6H_TICKS];
        k[K6H_NASSUMP] = 1u; assump[0] = test_lit;
        u64 d = kissat_sweep_solve(h, nv, rem);
        if (d == 20ULL) {
          u32 gl = (gv << 1) | (1u - wf);
          if (!kissat_assign_unit(h, gl)) { return 0xFFFFFFFFFFFFFFFFULL; }
          pht_merged[i] = 1u;
          kitten_add_live_clause(h, test_lit ^ 1u, 0xFFFFFFFFu);
          if (k[K6H_INCONS] != 0u) { h->inconsistent = 1ULL; return 0xFFFFFFFFFFFFFFFFULL; }
          kissat_sweep_rearm(h, gv);
          h->sweep_cnt = h->sweep_cnt + 1ULL;
        } else if (d == 10ULL && rbit < 64u) {
          kissat_sweep_refine_signatures(h, nv, rbit);
          smask = smask | (1ULL << rbit); rbit = rbit + 1u;
        }
      }
    }
    i = i + 1u;
  }
  return (h->inconsistent != 0ULL) ? 0xFFFFFFFFFFFFFFFFULL : (u64)rbit;
}

u64 kissat_sweep_equivalence_classes(FullHdr *h, u32 nv, u32 rbit_in, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 1ULL; }
  u32 *scr = (u32 *)h->scratch_buf; u32 *pht_next = scr + PHT_NEXT;
  u32 *pht_merged = scr + (PHT_NEXT + mv);
  u32 *k = scr + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u32 *assump = k + (32u + 9u * kmv); u8 *kvals = (u8 *)(k + (32u + 10u * kmv));
  u32 *cone_v = (u32 *)h->work_stk1; u32 *eqb = (u32 *)h->work_stk2;
  u32 *fl = (u32 *)h->flags;
  u32 *heads = (u32 *)h->shrink_stk; u32 *pols = (u32 *)h->min_clr;
  k[K6H_NEQ] = 0u;
  u32 rbit = rbit_in;
  u64 smask = (rbit >= 64u) ? 0xFFFFFFFFFFFFFFFFULL : ((1ULL << rbit) - 1ULL);
  kissat_sweep_build_partition_table(h, nv, smask);
  u32 ncls = kissat_sweep_extract_partition_table(h, nv, smask);
  u32 neq = 0u; u32 steps = (nv << 2) + 64u;
  while (ncls > 0u && steps > 0u && h->inconsistent == 0ULL && h->oom == 0ULL &&
         h->fuel > 0ULL && (u64)k[K6H_TICKS] < tick_lim) {
    steps = steps - 1u;
    u32 a = heads[ncls - 1u]; u32 c = pht_next[a];
    if (c >= nv) { ncls = ncls - 1u; continue; }
    u32 gv_a = cone_v[a]; u32 gv_c = cone_v[c];
    if (pht_merged[a] != 0u || pht_merged[c] != 0u ||
        (fl[gv_a] & FL_ACTIVE) == 0u || (fl[gv_c] & FL_ACTIVE) == 0u) {
      pht_next[a] = pht_next[c];
      if (pht_next[a] >= nv) { ncls = ncls - 1u; }
      continue;
    }
    u32 pa = pols[a] & 1u; u32 pc = pols[c] & 1u; u32 pol = pa ^ pc;
    u32 fa = (kvals[a << 1] == (u8)1) ? (a << 1) : ((a << 1) | 1u);
    u32 fc = (kvals[c << 1] == (u8)1) ? (c << 1) : ((c << 1) | 1u);
    if (kitten_flip_literal(h, fa) || kitten_flip_literal(h, fc)) {
      if (rbit < 64u) { kissat_sweep_refine_signatures(h, nv, rbit); rbit = rbit + 1u; }
      ncls = kissat_sweep_refine_partition(h, nv, ncls);
      continue;
    }
    u64 rem1 = tick_lim - (u64)k[K6H_TICKS];
    k[K6H_NASSUMP] = 2u; assump[0] = a << 1; assump[1] = (c << 1) | (1u ^ pol);
    u64 d1 = kissat_sweep_solve(h, nv, rem1);
    if (d1 == 10ULL) {
      if (rbit < 64u) { kissat_sweep_refine_signatures(h, nv, rbit); rbit = rbit + 1u; }
      ncls = kissat_sweep_refine_partition(h, nv, ncls);
      continue;
    }
    if (d1 != 20ULL || (u64)k[K6H_TICKS] >= tick_lim) {
      pht_next[a] = pht_next[c];
      if (pht_next[a] >= nv) { ncls = ncls - 1u; }
      continue;
    }
    u64 rem2 = tick_lim - (u64)k[K6H_TICKS];
    k[K6H_NASSUMP] = 2u; assump[0] = (a << 1) | 1u; assump[1] = (c << 1) | pol;
    u64 d2 = kissat_sweep_solve(h, nv, rem2);
    if (d2 == 10ULL) {
      if (rbit < 64u) { kissat_sweep_refine_signatures(h, nv, rbit); rbit = rbit + 1u; }
      ncls = kissat_sweep_refine_partition(h, nv, ncls);
      continue;
    }
    if (d2 != 20ULL) {
      pht_next[a] = pht_next[c];
      if (pht_next[a] >= nv) { ncls = ncls - 1u; }
      continue;
    }
    pht_merged[c] = 1u;
    pht_next[a] = pht_next[c];
    if (pht_next[a] >= nv) { ncls = ncls - 1u; }
    fl[gv_c] = fl[gv_c] & (~FL_SWEEP);
    kitten_add_live_clause(h, (a << 1) ^ 1u, (c << 1) | pol);
    if (k[K6H_INCONS] != 0u) { h->inconsistent = 1ULL; return 20ULL; }
    kitten_add_live_clause(h, a << 1, ((c << 1) | pol) ^ 1u);
    if (k[K6H_INCONS] != 0u) { h->inconsistent = 1ULL; return 20ULL; }
    if ((u64)neq < h->cur_vars) {
      eqb[neq << 1] = gv_a << 1; eqb[(neq << 1) + 1u] = (gv_c << 1) | pol;
      neq = neq + 1u; k[K6H_NEQ] = neq;
    }
    kissat_sweep_rearm(h, gv_a);
    kissat_sweep_rearm(h, gv_c);
    h->sweep_cnt = h->sweep_cnt + 1ULL;
  }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}

bool kissat_sweep_substitute_arena(FullHdr *h, u32 cr, u32 rl) {
  if ((u64)cr + 3ULL > h->arena_len) { return true; }
  u32 *ar = (u32 *)h->arena; u32 hdr = ar[cr]; u32 sz = ar[(u64)cr + 2ULL];
  if ((hdr & PH_GARB) != 0u || sz < 3u || (u64)cr + 3ULL + (u64)sz > h->arena_len) {
    return true;
  }
  u32 *repr = (u32 *)h->repr; u8 *lm = (u8 *)h->lit_mark; u32 *tmp = (u32 *)h->tmp_lits;
  u64 nlits = h->cur_vars << 1;
  bool chg = false; u32 k = 0u;
  while (k < sz) {
    u32 l = ar[(u64)cr + 3ULL + (u64)k];
    if ((u64)l < nlits && kissat_congruence_find(repr, l) != l) { chg = true; break; }
    k = k + 1u;
  }
  if (!chg) {
    if (!kissat_push_watch(h, rl, sz & PW_LIT_MASK, cr, 2u)) { h->oom = 1ULL; }
    return true;
  }
  bool has_rl = false;
  u32 hk = 0u;
  while (hk < sz) {
    if (ar[(u64)cr + 3ULL + (u64)hk] == rl) { has_rl = true; break; }
    hk = hk + 1u;
  }
  bool taut = false; u32 nsz = 0u; k = 0u;
  while (k < sz) {
    u32 x = ar[(u64)cr + 3ULL + (u64)k];
    u32 rx = ((u64)x < nlits) ? kissat_congruence_find(repr, x) : x;
    if ((u64)rx < nlits) {
      if (lm[rx ^ 1u] != (u8)0) { taut = true; break; }
      if (lm[rx] == (u8)0 && (u64)nsz < h->max_vars) {
        lm[rx] = (u8)1; tmp[nsz] = rx; nsz = nsz + 1u;
      }
    }
    k = k + 1u;
  }
  k = 0u; while (k < nsz) { lm[tmp[k]] = (u8)0; k = k + 1u; }
  if (taut || nsz <= 2u) {
    ar[cr] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    if (!taut && nsz == 0u) { h->inconsistent = 1ULL; return false; }
    if (!taut && nsz == 1u && !kissat_assign_unit(h, tmp[0])) { return false; }
    if (!taut && nsz == 2u) {
      u64 ab = kissat_new_binary_clause(h, tmp[0], tmp[1]);
      if (ab == 20ULL) { return false; }
      if (ab == 2ULL) { h->oom = 1ULL; }
    }
    return true;
  }
  k = 0u; while (k < nsz) { ar[(u64)cr + 3ULL + (u64)k] = tmp[k]; k = k + 1u; }
  if (nsz < sz) {
    ar[(u64)cr + 2ULL] = nsz; ar[(u64)cr + 1ULL] = 2u;
    if ((hdr & PH_SHRK) == 0u) {
      ar[cr] = hdr | PH_SHRK; ar[(u64)cr + 3ULL + (u64)sz - 1ULL] = 0xFFFFFFFFu;
    }
  }
  if (!has_rl && !kissat_push_watch(h, rl, nsz & PW_LIT_MASK, cr, 2u)) { h->oom = 1ULL; }
  return true;
}

bool kissat_sweep_substitute_literal(FullHdr *h, u32 l, u32 rl) {
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u64 nlits = h->cur_vars << 1;
  u64 guard = (u64)wvec[((u64)l << 1) + 1ULL];
  while (guard > 0ULL && wvec[((u64)l << 1) + 1ULL] > 0u &&
         h->oom == 0ULL && h->inconsistent == 0ULL) {
    guard = guard - 1ULL;
    u64 off = (u64)wvec[(u64)l << 1];
    u64 sz = (u64)wvec[((u64)l << 1) + 1ULL];
    u32 w0 = wstk[off];
    if ((w0 & PW_BIN_FLAG) != 0u) {
      wvec[(u64)l << 1] = (u32)(off + 1ULL);
      wvec[((u64)l << 1) + 1ULL] = (u32)(sz - 1ULL);
      h->wusable = h->wusable + 1ULL;
      u32 ot = w0 & PW_LIT_MASK;
      if ((u64)ot < nlits) {
        u64 ooff = (u64)wvec[(u64)ot << 1];
        u64 osz = (u64)wvec[((u64)ot << 1) + 1ULL];
        if (osz > 0ULL) {
          u64 op = ooff; u64 oq = ooff; u64 oend = ooff + osz; bool orem = false;
          while (op < oend) {
            u32 ow = wstk[op]; op = op + 1ULL;
            if ((ow & PW_BIN_FLAG) != 0u) {
              if (!orem && (ow & PW_LIT_MASK) == l) { orem = true; }
              else { wstk[oq] = ow; oq = oq + 1ULL; }
            } else if (op < oend) {
              wstk[oq] = ow; wstk[oq + 1ULL] = wstk[op]; oq = oq + 2ULL; op = op + 1ULL;
            }
          }
          u64 ok = oq; while (ok < oend) { wstk[ok] = 0xFFFFFFFFu; ok = ok + 1ULL; }
          wvec[((u64)ot << 1) + 1ULL] = (u32)(oq - ooff);
          h->wusable = h->wusable + (oend - oq);
          if (orem && h->num_binary > 0ULL) { h->num_binary = h->num_binary - 1ULL; }
        }
      }
      u32 rot = ot;
      if ((u64)rot >= nlits || rl == (rot ^ 1u)) { continue; }
      if (rl == rot) { if (!kissat_assign_unit(h, rl)) { return false; } continue; }
      u64 ab = kissat_new_binary_clause(h, rl, rot);
      if (ab == 20ULL) { return false; }
      if (ab == 2ULL) { h->oom = 1ULL; return true; }
      continue;
    }
    if (sz < 2ULL) { wvec[((u64)l << 1) + 1ULL] = 0u; break; }
    u32 cr = wstk[off + 1ULL];
    wvec[(u64)l << 1] = (u32)(off + 2ULL);
    wvec[((u64)l << 1) + 1ULL] = (u32)(sz - 2ULL);
    h->wusable = h->wusable + 2ULL;
    if (!kissat_sweep_substitute_arena(h, cr, rl)) { return false; }
  }
  return h->inconsistent == 0ULL;
}

bool kissat_sweep_dense_substitute(FullHdr *h, u32 neq) {
  if (neq == 0u || h->inconsistent != 0ULL) { return h->inconsistent == 0ULL; }
  u32 *repr = (u32 *)h->repr; u32 *eqb = (u32 *)h->work_stk2;
  i8 *vals = (i8 *)h->values; u32 *fl = (u32 *)h->flags;
  u64 cv = h->cur_vars; u64 nlits = cv << 1;
  u64 ei = 0ULL;
  while (ei < (u64)neq && h->oom == 0ULL && h->inconsistent == 0ULL) {
    u32 a = eqb[ei << 1]; u32 b = eqb[(ei << 1) + 1u];
    ei = ei + 1ULL;
    if ((u64)a >= nlits || (u64)b >= nlits) { continue; }
    u32 ra = kissat_congruence_find(repr, a);
    u32 rb = kissat_congruence_find(repr, b);
    if (ra == rb) { continue; }
    if (ra == (rb ^ 1u)) { h->inconsistent = 1ULL; return false; }
    if (rb < ra) { u32 tmp = ra; ra = rb; rb = tmp; }
    i8 va = vals[ra]; i8 vb = vals[rb];
    if (va != (i8)0 && vb != (i8)0) {
      if (va != vb) { h->inconsistent = 1ULL; return false; }
      continue;
    }
    if (va != (i8)0) {
      u32 u = (va > (i8)0) ? rb : (rb ^ 1u);
      if (!kissat_assign_unit(h, u)) { return false; }
      continue;
    }
    if (vb != (i8)0) {
      u32 u = (vb > (i8)0) ? ra : (ra ^ 1u);
      if (!kissat_assign_unit(h, u)) { return false; }
      continue;
    }
    if ((fl[ra >> 1] & FL_ACTIVE) == 0u || (fl[rb >> 1] & FL_ACTIVE) == 0u) { continue; }
    repr[rb] = ra;
    repr[rb ^ 1u] = ra ^ 1u;
    fl[rb >> 1] = fl[rb >> 1] & (~(FL_SWEEP | 0x40000000u | 0x20000000u));
    h->sweep_cnt = h->sweep_cnt + 1ULL;
    if (!kissat_sweep_substitute_literal(h, rb, ra)) { return false; }
    if (!kissat_sweep_substitute_literal(h, rb ^ 1u, ra ^ 1u)) { return false; }
    u64 ab1 = kissat_new_binary_clause(h, rb | 0u, ra ^ 1u);
    if (ab1 == 20ULL) { return false; }
    if (ab1 == 2ULL) { h->oom = 1ULL; return true; }
    u64 ab2 = kissat_new_binary_clause(h, rb ^ 1u, ra);
    if (ab2 == 20ULL) { return false; }
    if (ab2 == 2ULL) { h->oom = 1ULL; return true; }
  }
  if (h->inconsistent != 0ULL) { return false; }
  return kissat_dense_propagate(h);
}

u64 kissat_sweep_variable(FullHdr *h, u32 root_v, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return 1ULL; }
  u32 *s_repr = (u32 *)h->repr;
  if (kissat_congruence_find(s_repr, root_v << 1) != (root_v << 1)) { return 1ULL; }
  u64 pk = kissat_sweep_add_cone(h, root_v);
  u32 nv = (u32)(pk & 0xFFFFULL); u32 nc = (u32)(pk >> 16);
  u32 *cone_v = (u32 *)h->work_stk1; u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  if (k[K6H_INCONS] != 0u) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    h->inconsistent = 1ULL; return 20ULL;
  }
  if (nv < 2u || nc == 0u) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    return 1ULL;
  }
  u32 rbit = kissat_sweep_simulate(h, nv, tick_lim);
  if (rbit == 0xFFFFFFFFu) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    h->inconsistent = 1ULL; return 20ULL;
  }
  if (rbit == 0u) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    return 1ULL;
  }
  u64 ur = kissat_sweep_backbone_units(h, nv, rbit, tick_lim);
  if (ur == 0xFFFFFFFFFFFFFFFFULL) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    return 20ULL;
  }
  u64 cr = kissat_sweep_equivalence_classes(h, nv, (u32)ur, tick_lim);
  u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
  if (cr == 20ULL || h->inconsistent != 0ULL) { return 20ULL; }
  u32 neq = k[K6H_NEQ];
  if (neq > 0u && !kissat_sweep_dense_substitute(h, neq)) { return 20ULL; }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}

void kissat_sweep_candidate_sift(u32 *cands, u32 *deg, u32 start, u32 n) {
  u32 r = start;
  while (true) {
    u32 c = (r << 1) + 1u;
    if (c >= n) { break; }
    if (c + 1u < n && deg[cands[c + 1u]] > deg[cands[c]]) { c = c + 1u; }
    if (deg[cands[r]] >= deg[cands[c]]) { break; }
    u32 tmp = cands[r]; cands[r] = cands[c]; cands[c] = tmp;
    r = c;
  }
}

u32 kissat_sweep_collect_candidates(FullHdr *h) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL) { return 0u; }
  u32 *gu = (u32 *)h->glue_used;
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u64 max_occ = (u64)(1024u << comp);
  u64 cur = (u64)gu[SWP_GU_CURSOR];
  if (cur >= cv) { cur = 0ULL; }
  u32 *cands = (u32 *)h->tarjan_reach; u32 *deg = (u32 *)h->work_stk2;
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values;
  u32 nc = 0u; u64 step = 0ULL;
  while (step < cv) {
    u64 v = cur + step;
    if (v >= cv) { v = v - cv; }
    if ((fl[v] & (FL_ACTIVE | FL_SWEEP)) == (FL_ACTIVE | FL_SWEEP) && vals[v << 1] == (i8)0) {
      u64 dp = kissat_count_occurrences(h, (u32)(v << 1), max_occ);
      u64 dn = kissat_count_occurrences(h, (u32)((v << 1) | 1ULL), max_occ);
      if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
        u64 d = dp + dn;
        u32 d32 = (d > 0x3FFFFFFFULL) ? 0x3FFFFFFFu : (u32)d;
        u32 flv = fl[v];
        if ((flv & FL_SWEEP_INR) == 0u) {
          d32 = d32 | (((flv & FL_SWEEP_INC) != 0u) ? 0x40000000u : 0x80000000u);
        }
        deg[v] = d32;
        cands[nc] = (u32)v; nc = nc + 1u;
      }
    }
    step = step + 1ULL;
  }
  if (nc < 2u) { return nc; }
  u32 s = nc >> 1;
  while (s > 0u) { s = s - 1u; kissat_sweep_candidate_sift(cands, deg, s, nc); }
  u32 end = nc;
  while (end > 1u) {
    end = end - 1u;
    u32 t = cands[0]; cands[0] = cands[end]; cands[end] = t;
    kissat_sweep_candidate_sift(cands, deg, 0u, end);
  }
  return nc;
}

u64 kissat_sweep_variables(FullHdr *h, u64 budget, u64 tick_lim) {
  u32 *gu = (u32 *)h->glue_used;
  gu[33] = 0xFFFFFFFFu;
  gu[SWP_GU_SWEPT] = 0u;
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || budget == 0ULL || tick_lim == 0ULL) { return 1ULL; }
  if (!kissat_dense_propagate(h)) { return 20ULL; }
  u64 cv = h->cur_vars;
  if (cv == 0ULL) { return 1ULL; }
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values;
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u64 max_occ = (u64)(1024u << comp);
  bool need_mark = (gu[SWP_GU_INCOMPLETE] == 0u);
  if (!need_mark) {
    u64 rem_inc = 0ULL; u64 v = 0ULL;
    while (v < cv) {
      if ((fl[v] & (FL_ACTIVE | FL_SWEEP | FL_SWEEP_INC)) ==
          (FL_ACTIVE | FL_SWEEP | FL_SWEEP_INC)) {
        if (vals[v << 1] == (i8)0) {
          u64 dp = kissat_count_occurrences(h, (u32)(v << 1), max_occ);
          u64 dn = kissat_count_occurrences(h, (u32)((v << 1) | 1ULL), max_occ);
          if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
            rem_inc = rem_inc + 1ULL;
          } else {
            fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
          }
        } else {
          fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
        }
      }
      v = v + 1ULL;
    }
    if (rem_inc == 0ULL) {
      if (gu[SWP_GU_COMPLETED] < 0xFFFFFFFFu) {
        gu[SWP_GU_COMPLETED] = gu[SWP_GU_COMPLETED] + 1u;
      }
      comp = gu[SWP_GU_COMPLETED];
      if (comp > 5u) { comp = 5u; }
      max_occ = (u64)(1024u << comp);
      need_mark = true;
    }
  }
  if (need_mark) {
    u64 v = 0ULL;
    while (v < cv) {
      if ((fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) {
        u64 dp = kissat_count_occurrences(h, (u32)(v << 1), max_occ);
        u64 dn = kissat_count_occurrences(h, (u32)((v << 1) | 1ULL), max_occ);
        if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
          fl[v] = (fl[v] & (~FL_SWEEP_INR)) | FL_SWEEP | FL_SWEEP_INC;
        } else {
          fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
        }
      } else {
        fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
      }
      v = v + 1ULL;
    }
    gu[SWP_GU_INCOMPLETE] = 1u;
    gu[SWP_GU_CURSOR] = 0u;
  }
  u32 *rp_arr = (u32 *)h->repr;
  u64 nlits_sw = cv << 1;
  u64 ri_sw = 0ULL;
  while (ri_sw < nlits_sw) { rp_arr[ri_sw] = (u32)ri_sw; ri_sw = ri_sw + 1ULL; }
  u32 *cands = (u32 *)h->tarjan_reach;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 *eqb = (u32 *)h->work_stk2;
  u64 rem_ticks = (tick_lim > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : tick_lim;
  u64 rem_b = budget;
  u32 nc = kissat_sweep_collect_candidates(h);
  u32 ci = 0u;
  while (ci < nc && rem_b > 0ULL && rem_ticks > 0ULL &&
         h->oom == 0ULL && h->fuel > 0ULL && h->inconsistent == 0ULL) {
    u32 v = cands[ci]; ci = ci + 1u;
    gu[SWP_GU_CURSOR] = ((u64)v + 1ULL < cv) ? (v + 1u) : 0u;
    if ((fl[v] & (FL_ACTIVE | FL_SWEEP)) == (FL_ACTIVE | FL_SWEEP) && vals[v << 1] == (i8)0) {
      fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
      rem_b = rem_b - 1ULL;
      u64 sw0 = h->sweep_cnt;
      if (kissat_sweep_variable(h, v, rem_ticks) == 20ULL) { return 20ULL; }
      if (h->propagated < h->trail_end && !kissat_dense_propagate(h)) { return 20ULL; }
      u64 spent = (u64)k[K6H_TICKS];
      rem_ticks = (spent >= rem_ticks) ? 0ULL : (rem_ticks - spent);
      if (h->sweep_cnt > sw0) {
        u32 neq = k[K6H_NEQ]; u32 ei = 0u;
        while (ei < neq && (u64)ei < cv) {
          u32 lit = eqb[ei << 1];
          if ((u64)lit < nlits_sw) {
            u32 rv = kissat_congruence_find(rp_arr, lit) >> 1;
            if ((u64)rv < cv && (fl[rv] & FL_ACTIVE) != 0u && vals[rv << 1] == (i8)0) {
              if ((fl[rv] & FL_SWEEP_INR) == 0u && (u64)nc < (cv << 1)) {
                cands[nc] = rv; nc = nc + 1u;
              }
              fl[rv] = fl[rv] | FL_SWEEP | FL_SWEEP_INR;
            }
          }
          ei = ei + 1u;
        }
      }
    }
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  u64 left_inc = 0ULL; u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & (FL_ACTIVE | FL_SWEEP | FL_SWEEP_INC)) ==
        (FL_ACTIVE | FL_SWEEP | FL_SWEEP_INC)) {
      if (vals[v << 1] == (i8)0) {
        u64 dp = kissat_count_occurrences(h, (u32)(v << 1), max_occ);
        u64 dn = kissat_count_occurrences(h, (u32)((v << 1) | 1ULL), max_occ);
        if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
          left_inc = 1ULL;
          break;
        }
      }
      fl[v] = fl[v] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
    }
    v = v + 1ULL;
  }
  if (left_inc == 0ULL) {
    gu[SWP_GU_INCOMPLETE] = 0u;
    gu[SWP_GU_CURSOR] = 0u;
    if (gu[SWP_GU_COMPLETED] < 0xFFFFFFFFu) {
      gu[SWP_GU_COMPLETED] = gu[SWP_GU_COMPLETED] + 1u;
    }
  }
  u64 swept = budget - rem_b;
  gu[SWP_GU_SWEPT] = (swept > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : (u32)swept;
  return 1ULL;
}

u64 kissat_sweep(FullHdr *h, u64 budget, u64 tick_lim) {
  if (kitten_max_vars(h->scratch_cap) == 0ULL || budget == 0ULL || tick_lim == 0ULL) {
    return 1ULL;
  }
  u32 *tmk = (u32 *)h->tarjan_mark; u64 cv = h->cur_vars;
  u64 i = 0ULL; while (i < cv) { tmk[i] = 0u; i = i + 1ULL; }
  if (kissat_sweep_variables(h, budget, tick_lim) == 20ULL) { return 20ULL; }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Sweep
