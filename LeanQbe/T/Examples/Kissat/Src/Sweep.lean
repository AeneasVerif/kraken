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

Mirrors upstream `kissat/src/sweep.c` (`21` live functions, DAG level `L4`):
- `kissat_sweep_add_cone` (R4: `kissat_sweep_add_cone`)
- `kissat_sweep_refine_signatures` (R4: `kissat_sweep_refine_signatures`)
- `kissat_sweep_randomize_phases` (R4: `kissat_sweep_randomize_phases`)
- `kissat_sweep_solve` (R4: `kissat_sweep_solve`)
- `kissat_sweep_simulate` (R4: `kissat_sweep_simulate`)
- `kissat_sweep_backbone_units` (R4: `kissat_sweep_backbone_units`)
- `kissat_sweep_equivalence_classes` (R4: `kissat_sweep_equivalence_classes`)
- `kissat_sweep_substitute_arena` (R4: `kissat_sweep_substitute_arena`)
- `kissat_sweep_substitute_literal` (R4: `kissat_sweep_substitute_literal`)
- `kissat_sweep_variable` (R4: `kissat_sweep_variable`)
- `kissat_sweep_collect_candidates` (R4: `kissat_sweep_collect_candidates`)
- `kissat_sweep_variables` (R4: `kissat_sweep_variables`)
- `kissat_sweep` (R4: `kissat_sweep`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! sweep "#include \"kissat_internal.h\"

extern void kissat_mark_added_literal(FullHdr *h, u32 lit);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern u64 kissat_new_binary_clause_raw(FullHdr *h, u32 a, u32 b);
extern bool kissat_assign_unit(FullHdr *h, u32 lit);
extern u64 kissat_count_occurrences(FullHdr *h, u32 lit, u64 cap);
extern bool kissat_dense_propagate(FullHdr *h);
extern u32 kissat_congruence_find(u32 *repr, u32 l);
extern u64 kitten_max_vars(u64 cap);
extern void kitten_init(FullHdr *h, u32 nv);
extern bool kitten_add_clause(FullHdr *h, u32 *lits, u32 sz);
extern u32 kitten_save_core_to_top(FullHdr *h, u32 top_end);
extern u64 kitten_solve(FullHdr *h, u64 tick_lim);
extern bool kitten_flip_literal(FullHdr *h, u32 lit);
extern void kissat_forward_mark_removed_clause(FullHdr *h, u32 cref);

bool kissat_sweep_apply_core(FullHdr *h, u32 start_off, u32 core_cnt) {
  if (core_cnt == 0u || h->inconsistent != 0ULL) { return h->inconsistent == 0ULL; }
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  // -- local bugfix: (V2 WP-2) bound cid < nc (learned clauses in solve exceed orig nc).
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL]; u32 nc = k[K6H_NC];
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  u32 *k_ext = ((u32 *)h->scratch_buf) + (1280u + mv_cap); i8 *vals = (i8 *)h->values;

  u32 idx = core_cnt;
  while (idx > 0u) {
    idx = idx - 1u;
    u32 cid = arena[start_off + idx];
    if (cid >= nc) { continue; }
    u32 csz_raw = cl_sz[cid];
    u32 sz = csz_raw & K6_CL_SZ_MASK;
    u32 off = cl_off[cid];
    bool sat = false; u32 n_zero = 0u; u32 unit = 0xFFFFFFFFu;
    u32 j = 0u;
    while (j < sz) {
      u32 il = arena[off + j];
      u32 gl = (k_ext[il >> 1] << 1) | (il & 1u);
      i8 v = vals[gl];
      if (v > (i8)0) { sat = true; break; }
      if (v == (i8)0) {
        n_zero = n_zero + 1u;
        unit = gl;
      }
      j = j + 1u;
    }
    if (sat) { continue; }
    if (n_zero == 0u) { h->inconsistent = 1ULL; return false; }
    if (n_zero == 1u) {
      if (!kissat_assign_unit(h, unit)) { return false; }
      h->sweep_cnt = h->sweep_cnt + 1ULL;
    }
  }
  return h->inconsistent == 0ULL;
}

bool kissat_sweep_add_imported_clause(FullHdr *h, u32 *lits, u32 sz) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return false; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *k = scr + (1280u + (mv_cap << 1));
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN];
  if (sz == 1u && (nc >= k[K6H_MAX_CL] || off + 1u > k[K6H_ACAP])) { return false; }
  if (sz > 1u && (nc >= k[K6H_MAX_CL] || off + sz > k[K6H_ACAP])) { return false; }
  u32 *gu = (u32 *)h->glue_used;
  u32 *k_imp = scr + 1280u;
  u32 *k_ext = k_imp + mv_cap;
  u32 *cone_v = (u32 *)h->work_stk1;
  u32 n_imp = gu[35];
  u32 xi = 0u;
  while (xi < sz) {
    u32 lin = lits[xi]; u32 ci = lin >> 1;
    u32 ki = k_imp[ci];
    if (ki == 0xFFFFFFFFu) {
      ki = n_imp;
      k_imp[ci] = ki;
      k_ext[ki] = cone_v[ci];
      n_imp = n_imp + 1u;
    }
    lits[xi] = (ki << 1) | (lin & 1u);
    xi = xi + 1u;
  }
  gu[35] = n_imp;
  return kitten_add_clause(h, lits, sz);
}

u64 kissat_sweep_add_cone(FullHdr *h, u32 root_v) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return 0ULL; }
  u32 max_orig = mv * 3u;
  u32 *gu = (u32 *)h->glue_used;
  u64 k_init = ((u64)gu[0]) | (((u64)gu[1]) << 32);
  u64 k_gen = k_init;
  k_init = k_init + 1ULL;
  gu[0] = (u32)k_init; gu[1] = (u32)(k_init >> 32);
  gu[2] = (u32)k_gen; gu[3] = (u32)(k_gen >> 32);
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u32 vlim = 256u << comp;
  u32 clim = 1024u << comp;
  u32 depth_lim = (comp > 0u) ? 3u : 2u;
  u32 *cone_v = (u32 *)h->work_stk1; u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *sw_refs = (u32 *)h->shrink_stk; u64 sw_max = h->max_vars; u64 sw_n = 0ULL;
  bool sw_ovf = false;
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena; i8 *vals = (i8 *)h->values; u32 *tmp = (u32 *)h->tmp_lits;
  u32 *fl = (u32 *)h->flags; u32 *s_repr = (u32 *)h->repr;
  u32 mv_c = (mv < vlim) ? mv : vlim;
  u32 mc_c = (max_orig < clim) ? max_orig : clim;
  u64 cv_raw = h->cur_vars;
  u32 cv_cap = (cv_raw < (u64)mv) ? (u32)cv_raw : mv;
  u32 vlim64 = vlim + 64u;
  u32 cone_cap = (vlim64 < cv_cap) ? vlim64 : cv_cap;
  u32 mv_alloc = 256u;
  while (mv_alloc < cone_cap && mv_alloc < mv) { mv_alloc = mv_alloc << 1; }
  if (mv_alloc > mv) { mv_alloc = mv; }
  kitten_init(h, mv_alloc);
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  k[25] = 0u;
  u32 *k_imp = ((u32 *)h->scratch_buf) + 1280u;
  gu[35] = 0u;
  u32 nv = 1u; u32 nc = 0u;
  cone_v[0] = root_v; k_imp[0] = 0xFFFFFFFFu; tmk[root_v] = 1u;
  u32 qi = 0u; u32 depth = 0u; bool limit_reached = false;
  while (qi < nv && depth < depth_lim && !limit_reached && nc < mc_c) {
    u32 layer_start = qi; u32 layer_end = nv; depth = depth + 1u;
    while (qi < layer_end && !limit_reached && nc < mc_c) {
      u32 cv = cone_v[qi]; u32 map_c = tmk[cv] - 1u;
      qi = qi + 1u;
      u32 pol = 0u;
      while (pol < 2u && !limit_reached) {
        u32 lit = (cv << 1) | pol;
        u64 off = (u64)wvec[(u64)lit << 1];
        u64 end = off + (u64)wvec[((u64)lit << 1) + 1ULL];
        u64 p = off;
        while (p < end && !limit_reached) {
          u32 w0 = wstk[p]; p = p + 1ULL;
          if ((w0 & PW_BIN_FLAG) != 0u) {
            u32 ot = w0 & PW_LIT_MASK; u32 ov = ot >> 1;
            if ((u64)ov >= h->cur_vars ||
                (fl[ov] & FL_ACTIVE) == 0u || s_repr[ov << 1] != (ov << 1)) { continue; }
            i8 ovv = vals[ot];
            if (ovv > (i8)0) { continue; }
            if (ov == cv) {
              if (ot == lit) {
                tmp[0] = (map_c << 1) | pol;
                if (kissat_sweep_add_imported_clause(h, tmp, 1u)) {
                  nc = nc + 1u;
                  if (k[K6H_INCONS] != 0u) { limit_reached = true; }
                } else { limit_reached = true; }
              }
              continue;
            }
            if (ovv < (i8)0) {
              tmp[0] = (map_c << 1) | pol;
              if (kissat_sweep_add_imported_clause(h, tmp, 1u)) {
                nc = nc + 1u;
                if (k[K6H_INCONS] != 0u) { limit_reached = true; }
              } else { limit_reached = true; }
              continue;
            }
            if (tmk[ov] != 0u && tmk[ov] - 1u < layer_start) { continue; }
            u32 saved_nv = nv;
            if (tmk[ov] == 0u) {
              if (nv >= mv_alloc) { limit_reached = true; break; }
              cone_v[nv] = ov; k_imp[nv] = 0xFFFFFFFFu; nv = nv + 1u; tmk[ov] = nv;
            }
            tmp[0] = (map_c << 1) | pol;
            tmp[1] = ((tmk[ov] - 1u) << 1) | (ot & 1u);
            if (kissat_sweep_add_imported_clause(h, tmp, 2u)) {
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
            if ((ar[cr] & (PH_GARB | PH_RED | PH_SWEPT)) != 0u || sz < 3u ||
                (u64)cr + 3ULL + (u64)sz > h->arena_len) { continue; }
            u32 saved_nv = nv; bool drop = false; u32 cnt = 0u; u32 idx = 0u;
            while (idx < sz) {
              u32 l = ar[(u64)cr + 3ULL + (u64)idx];
              i8 lv_val = vals[l];
              if (lv_val > (i8)0) {
                kissat_forward_mark_removed_clause(h, cr);
                ar[cr] = ar[cr] | PH_GARB;
                h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
                if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
                drop = true; break;
              }
              if (lv_val == (i8)0) {
                u32 lv = l >> 1;
                if ((fl[lv] & FL_ACTIVE) == 0u || s_repr[lv << 1] != (lv << 1)) {
                  drop = true; break;
                }
                u32 ltm = tmk[lv];
                if (ltm == 0u) {
                  if (nv >= mv_alloc) { limit_reached = true; drop = true; break; }
                  cone_v[nv] = lv; k_imp[nv] = 0xFFFFFFFFu; nv = nv + 1u; tmk[lv] = nv;
                }
                tmp[cnt] = ((tmk[lv] - 1u) << 1) | (l & 1u); cnt = cnt + 1u;
              }
              idx = idx + 1u;
            }
            if (drop) {
              while (nv > saved_nv) { nv = nv - 1u; tmk[cone_v[nv]] = 0u; }
              continue;
            }
            if (kissat_sweep_add_imported_clause(h, tmp, cnt)) {
              ar[cr] = ar[cr] | PH_SWEPT;
              if (sw_n < sw_max) { sw_refs[sw_n] = cr; sw_n = sw_n + 1ULL; }
              else { sw_ovf = true; }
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
  u32 miv_end = gu[5];
  u32 need_lits = miv_end << 1;
  u32 ksz = gu[4];
  if (ksz < need_lits) {
    if (ksz == 0u) { ksz = 4u; }
    while (ksz < need_lits && ksz < 0x80000000u) { ksz = ksz << 1; }
    gu[4] = ksz;
  }
  u32 n_imp = gu[35];
  u32 te = k[K6H_TRL_END];
  k[K6H_NV] = n_imp;
  k[K6H_UNASS] = (te <= n_imp) ? (n_imp - te) : 0u;
  if (n_imp == 0u) {
    k[K6H_QFIRST] = 0xFFFFFFFFu; k[K6H_QLAST] = 0xFFFFFFFFu; k[K6H_QSEARCH] = 0xFFFFFFFFu;
    k[K6H_QSTAMP] = 0u;
  } else {
    u32 kmv = k[K6H_MAX_V];
    u32 *qnext = k + (32u + 3u * kmv);
    k[K6H_QLAST] = n_imp - 1u; k[K6H_QSEARCH] = n_imp - 1u;
    k[K6H_QSTAMP] = n_imp; qnext[n_imp - 1u] = 0xFFFFFFFFu;
  }
  if (sw_ovf) {
    u64 cp = 0ULL;
    while (cp < h->arena_len) {
      ar[cp] = ar[cp] & (~PH_SWEPT);
      u64 np = (u64)kissat_arena_next(h, (u32)cp);
      if (np <= cp) { break; }
      cp = np;
    }
  } else {
    u64 si = 0ULL;
    while (si < sw_n) {
      u32 scr_r = sw_refs[si];
      ar[scr_r] = ar[scr_r] & (~PH_SWEPT);
      si = si + 1ULL;
    }
  }
  return (u64)nv | ((u64)nc << 16);
}

void kissat_sweep_refine_signatures(FullHdr *h, u32 nv, u32 bit_idx) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return; }
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *k_imp = scr + 1280u;
  u32 *k = scr + (1280u + (mv << 1));
  u32 kmv = k[K6H_MAX_V]; u32 n_imp = k[K6H_NV];
  u8 *vals = (u8 *)(k + (32u + 10u * kmv));
  u64 mask = 1ULL << (u64)(bit_idx & 63u); u32 i = 0u;
  while (i < nv) {
    u32 gv = cone_v[i]; u32 ki = k_imp[i];
    if (ki < n_imp && vals[ki << 1] == (u8)1) { sig[gv] = sig[gv] | mask; }
    else { sig[gv] = sig[gv] & (~mask); }
    i = i + 1u;
  }
}

void kissat_sweep_randomize_phases(FullHdr *h, u32 nv) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 kmv = k[K6H_MAX_V]; u32 knv = k[K6H_NV];
  u32 *flags = k + (32u + 6u * kmv);
  u32 *gu = (u32 *)h->glue_used;
  u32 vars = gu[4] >> 1;
  if (vars < knv) { vars = knv; }
  u64 rng = ((u64)gu[2]) | (((u64)gu[3]) << 32);
  rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
  u32 rest = vars & (~63u);
  u32 i = 0u;
  while (i != rest) {
    u32 a = 0u;
    while (a < 8u) {
      u32 b = 0u;
      while (b < 8u) {
        u32 vi = i + (a << 3) + b;
        if (vi < knv) {
          u32 bit = (u32)((rng >> ((b << 3) + a)) & 1ULL);
          flags[vi] = (flags[vi] & (~1u)) | bit;
        }
        b = b + 1u;
      }
      a = a + 1u;
    }
    rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
    i = i + 64u;
  }
  u32 shift = 0u;
  while (i != vars) {
    if (i < knv) {
      u32 bit = (u32)((rng >> shift) & 1ULL);
      flags[i] = (flags[i] & (~1u)) | bit;
    }
    shift = shift + 1u;
    i = i + 1u;
  }
  gu[2] = (u32)rng; gu[3] = (u32)(rng >> 32);
  k[K6H_PHASE] = 0u;
}

u64 kissat_sweep_solve(FullHdr *h, u32 nv, u64 tick_lim) {
  kissat_sweep_randomize_phases(h, nv);
  return kitten_solve(h, tick_lim);
}

u32 kissat_sweep_simulate(FullHdr *h, u32 nv, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *cone_v = (u32 *)h->work_stk1; u64 *sig = (u64 *)h->sim_sig;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 i = 0u; while (i < nv) { sig[cone_v[i]] = 0ULL; i = i + 1u; }
  k[K6H_NASSUMP] = 0u;
  u64 rem0 = ((u64)k[K6H_TICKS] < tick_lim) ? (tick_lim - (u64)k[K6H_TICKS]) : 0ULL;
  u64 st0 = kissat_sweep_solve(h, nv, rem0);
  if (st0 == 20ULL) { return 0xFFFFFFFFu; }
  if (st0 != 10ULL) { return 0u; }
  kissat_sweep_refine_signatures(h, nv, 0u);
  return 1u;
}

u32 kissat_sweep_refine_partition_stack(FullHdr *h, u32 nv, u32 part_n) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0u; }
  u32 *part = (u32 *)h->sim_sig; u32 *part2 = (u32 *)h->wsort;
  u32 *k_ext = ((u32 *)h->scratch_buf) + (1280u + mv); i8 *vals_m = (i8 *)h->values;
  u32 *cone_elim = (u32 *)h->min_clr;
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u8 *kvals = (u8 *)(k + (32u + 10u * kmv));
  u32 out_n = 0u; u32 p = 0u;
  while (p < part_n) {
    u32 end_c = p;
    while (part[end_c] != 0xFFFFFFFFu) { end_c = end_c + 1u; }
    u32 nt = 0u; u32 q = p;
    while (q < end_c) {
      u32 other = part[q]; q = q + 1u;
      if (cone_elim[other >> 1] != 0u) { continue; }
      u32 go = (k_ext[other >> 1] << 1) | (other & 1u);
      if (vals_m[go] != (i8)0) { continue; }
      if (kvals[other] == (u8)1) { part2[out_n] = other; out_n = out_n + 1u; nt = nt + 1u; }
    }
    if (nt == 1u) { out_n = out_n - 1u; }
    else if (nt > 1u) { part2[out_n] = 0xFFFFFFFFu; out_n = out_n + 1u; }
    u32 nf = 0u; q = p;
    while (q < end_c) {
      u32 other = part[q]; q = q + 1u;
      if (cone_elim[other >> 1] != 0u) { continue; }
      u32 go = (k_ext[other >> 1] << 1) | (other & 1u);
      if (vals_m[go] != (i8)0) { continue; }
      if (kvals[other] == (u8)2) { part2[out_n] = other; out_n = out_n + 1u; nf = nf + 1u; }
    }
    if (nf == 1u) { out_n = out_n - 1u; }
    else if (nf > 1u) { part2[out_n] = 0xFFFFFFFFu; out_n = out_n + 1u; }
    p = end_c + 1u;
  }
  u32 ci = 0u; while (ci < out_n) { part[ci] = part2[ci]; ci = ci + 1u; }
  return out_n;
}

u64 kissat_sweep_backbone_units(FullHdr *h, u32 nv, u32 rbit_in, u64 tick_lim) {
  (void)rbit_in;
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 0ULL; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *k = scr + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u32 *lvl = k + 32u;
  u32 *assump = k + (32u + 9u * kmv); u8 *kvals = (u8 *)(k + (32u + 10u * kmv));
  u32 *k_imp = scr + 1280u; u32 *k_ext = k_imp + mv;
  u32 *cone_v = (u32 *)h->work_stk1;
  i8 *vals = (i8 *)h->values; u32 *fl = (u32 *)h->flags;
  u32 *bb = (u32 *)h->shrink_stk;
  u32 *part = (u32 *)h->sim_sig;
  u32 *cone_elim = (u32 *)h->min_clr;
  u32 bb_n = 0u; u32 part_n = 0u; u32 i = 0u;
  while (i < nv) {
    cone_elim[i] = 0u;
    u32 ki = k_imp[i];
    u32 gv = cone_v[i];
    if (ki != 0xFFFFFFFFu && (fl[gv] & FL_ACTIVE) != 0u && vals[gv << 1] == (i8)0) {
      u32 l0 = ki << 1;
      u32 cand = (kvals[l0] == (u8)2) ? (l0 | 1u) : l0;
      bb[bb_n] = cand; bb_n = bb_n + 1u;
      part[part_n] = cand; part_n = part_n + 1u;
    }
    i = i + 1u;
  }
  part[part_n] = 0xFFFFFFFFu; part_n = part_n + 1u;
  while (bb_n > 0u && h->inconsistent == 0ULL && h->fuel > 0ULL && (u64)k[K6H_TICKS] < tick_lim) {
    if (k[K6H_STATUS] == 10u) {
      u32 bq = 0u; u32 bp = 0u;
      while (bp < bb_n) {
        u32 bl = bb[bp]; bp = bp + 1u;
        if (!kitten_flip_literal(h, bl)) {
          bb[bq] = bl; bq = bq + 1u;
        }
      }
      bb_n = bq;
      if ((u64)k[K6H_TICKS] >= tick_lim || h->fuel == 0ULL) { break; }
    }
    if (bb_n == 0u) { break; }
    bb_n = bb_n - 1u;
    u32 blit = bb[bb_n];
    u32 gv = k_ext[blit >> 1];
    u32 gl = (gv << 1) | (blit & 1u);
    if ((fl[gv] & FL_ACTIVE) == 0u || vals[gl] != (i8)0) { continue; }
    if (lvl[blit >> 1] == 0u && kvals[blit] != (u8)0) {
      continue;
    }
    if (k[K6H_STATUS] == 10u && kitten_flip_literal(h, blit)) { continue; }
    u64 rem = ((u64)k[K6H_TICKS] < tick_lim) ? (tick_lim - (u64)k[K6H_TICKS]) : 0ULL;
    k[K6H_NASSUMP] = 1u; assump[0] = blit ^ 1u;
    u64 d = kissat_sweep_solve(h, nv, rem);
    if (d == 10ULL) {
      u32 bq = 0u; u32 bp = 0u;
      while (bp < bb_n) {
        u32 b2 = bb[bp]; bp = bp + 1u;
        u32 g2 = (k_ext[b2 >> 1] << 1) | (b2 & 1u);
        if (vals[g2] != (i8)0) { continue; }
        if (kvals[b2] == (u8)1) { bb[bq] = b2; bq = bq + 1u; }
      }
      bb_n = bq;
      part_n = kissat_sweep_refine_partition_stack(h, nv, part_n);
    } else if (d == 20ULL) {
      u32 acap = k[K6H_ACAP];
      u32 c_cnt = kitten_save_core_to_top(h, acap);
      u32 c_off = acap - c_cnt;
      if (c_cnt > 0u) {
        u32 kmv_f = k[K6H_MAX_V]; u32 kmc = k[K6H_MAX_CL]; u32 knc = k[K6H_NC];
        u32 *cl_off = k + (32u + 12u * kmv_f + (kmv_f >> 1) + (kmc << 2));
        u32 *cl_sz = cl_off + kmc; u32 *arena = cl_sz + kmc + 3u * kmv_f;
        i8 *fvals = (i8 *)h->values;
        u32 fi = 0u;
        while (fi < c_cnt) {
          u32 cid = arena[c_off + fi];
          if (cid < knc) {
            u32 csz_raw = cl_sz[cid];
            bool learned = (csz_raw & K6_CL_LEARNED) != 0u;
            u32 sz = csz_raw & K6_CL_SZ_MASK;
            u32 off = cl_off[cid];
            bool drop = false; u32 n_zero = 0u; u32 fj = 0u;
            while (fj < sz) {
              u32 il = arena[off + fj];
              u32 gl = (k_ext[il >> 1] << 1) | (il & 1u);
              i8 fv = fvals[gl];
              if (fv > (i8)0) { drop = true; break; }
              if (fv == (i8)0) {
                n_zero = n_zero + 1u;
                if (!learned && n_zero > 1u) { drop = true; break; }
              }
              fj = fj + 1u;
            }
            if (drop) { arena[c_off + fi] = 0xFFFFFFFFu; }
          }
          fi = fi + 1u;
        }
      }
      if (!kissat_sweep_apply_core(h, c_off, c_cnt)) {
        return 0xFFFFFFFFFFFFFFFFULL;
      }
      if (vals[gl] == (i8)0) {
        if (!kissat_assign_unit(h, gl)) { return 0xFFFFFFFFFFFFFFFFULL; }
        h->sweep_cnt = h->sweep_cnt + 1ULL;
      }
    }
  }
  return (h->inconsistent != 0ULL) ? 0xFFFFFFFFFFFFFFFFULL : (u64)part_n;
}

u64 kissat_sweep_substitute_arena(FullHdr *h, u32 cr, u32 l, u32 rl) {
  if ((u64)cr + 3ULL > h->arena_len) { return (1ULL << 32); }
  u32 *ar = (u32 *)h->arena; u32 hdr = ar[cr]; u32 sz = ar[(u64)cr + 2ULL];
  if ((hdr & PH_GARB) != 0u || sz < 3u || (u64)cr + 3ULL + (u64)sz > h->arena_len) {
    return (1ULL << 32);
  }
  i8 *vals = (i8 *)h->values; u32 *tmp = (u32 *)h->tmp_lits;
  bool sat = false; bool repr_watched = false; bool found = false;
  u32 nsz = 0u; u32 k = 0u;
  while (k < sz) {
    u32 other = ar[(u64)cr + 3ULL + (u64)k];
    if (other == l) {
      found = true;
      if ((u64)nsz < h->max_vars) { tmp[nsz] = rl; nsz = nsz + 1u; }
    } else if (other == rl) {
      repr_watched = true;
    } else if (other == (rl ^ 1u)) {
      sat = true; break;
    } else {
      i8 ov = vals[other];
      if (ov > (i8)0) { sat = true; break; }
      if (ov == (i8)0 && (u64)nsz < h->max_vars) { tmp[nsz] = other; nsz = nsz + 1u; }
    }
    k = k + 1u;
  }
  if (sat) {
    kissat_forward_mark_removed_clause(h, cr);
    ar[cr] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    if ((hdr & PH_RED) != 0u) {
      if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
    }
    else { if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; } }
    return (1ULL << 32);
  }
  if (!found) { return (1ULL << 32); }
  if (nsz == 0u) { h->inconsistent = 1ULL; return 0ULL; }
  if (nsz == 1u) { kissat_assign_unit(h, tmp[0]); return 0ULL; }
  if (nsz == 2u) {
    u32 ot = tmp[0] ^ tmp[1] ^ rl;
    u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
    u64 ooff = (u64)wvec[(u64)ot << 1]; u64 osz = (u64)wvec[((u64)ot << 1) + 1ULL];
    u64 op = 0ULL; bool replaced = false;
    while (op < osz) {
      u32 ow = wstk[ooff + op];
      if ((ow & PW_BIN_FLAG) != 0u) { op = op + 1ULL; }
      else if (op + 1ULL < osz) {
        if (wstk[ooff + op + 1ULL] == cr) {
          wstk[ooff + op] = (rl & PW_LIT_MASK) | PW_BIN_FLAG;
          u64 mv_i = op + 1ULL;
          while (mv_i + 1ULL < osz) {
            wstk[ooff + mv_i] = wstk[ooff + mv_i + 1ULL]; mv_i = mv_i + 1ULL;
          }
          wstk[ooff + osz - 1ULL] = 0xFFFFFFFFu;
          wvec[((u64)ot << 1) + 1ULL] = (u32)(osz - 1ULL);
          h->wusable = h->wusable + 1ULL;
          replaced = true; break;
        }
        op = op + 2ULL;
      } else { break; }
    }
    if (!replaced && !kissat_push_watch(h, ot, (rl & PW_LIT_MASK) | PW_BIN_FLAG, 0u, 1u)) {
      h->oom = 1ULL;
    }
    if ((hdr & PH_RED) != 0u) {
      if (h->num_redundant > 0ULL) { h->num_redundant = h->num_redundant - 1ULL; }
    }
    else {
      if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
      kissat_mark_added_literal(h, rl);
      kissat_mark_added_literal(h, ot);
    }
    h->num_binary = h->num_binary + 1ULL;
    ar[cr] = hdr | PH_GARB;
    h->arena_garbage = h->arena_garbage + 3ULL + (u64)sz;
    return (2ULL << 32) | (u64)ot;
  }
  k = 0u; while (k < nsz) { ar[(u64)cr + 3ULL + (u64)k] = tmp[k]; k = k + 1u; }
  if ((hdr & PH_RED) == 0u) {
    k = 0u; while (k < nsz) { kissat_mark_added_literal(h, tmp[k]); k = k + 1u; }
  }
  if (nsz < sz) {
    ar[(u64)cr + 2ULL] = nsz; ar[(u64)cr + 1ULL] = 2u;
    if ((hdr & PH_SHRK) == 0u) {
      ar[cr] = hdr | PH_SHRK; ar[(u64)cr + 3ULL + (u64)sz - 1ULL] = 0xFFFFFFFFu;
    }
  }
  return ((repr_watched ? 4ULL : 3ULL) << 32) | (u64)(nsz & PW_LIT_MASK);
}

bool kissat_sweep_substitute_literal(FullHdr *h, u32 l, u32 rl) {
  u64 nlits = h->cur_vars << 1;
  i8 *vals = (i8 *)h->values;
  // -- local bugfix: (cyber-v2 P2 C22a) validate bounds and unassigned l, rl on entry.
  if (h->inconsistent != 0ULL || (u64)l >= nlits || (u64)rl >= nlits ||
      vals[l] != (i8)0 || vals[rl] != (i8)0) {
    return h->inconsistent == 0ULL;
  }
  u32 *wvec = (u32 *)h->watch_vec; u32 *wstk = (u32 *)h->watch_stk;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  u64 dcap = (mv > 0u) ? 1280ULL : 0ULL;
  u64 dn = 0ULL;
  u64 off = (u64)wvec[(u64)l << 1];
  u64 sz = (u64)wvec[((u64)l << 1) + 1ULL];
  u64 pi = 0ULL; u64 qi = 0ULL;
  while (pi < sz && h->oom == 0ULL && h->inconsistent == 0ULL) {
    u32 w0 = wstk[off + pi]; pi = pi + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 ot = w0 & PW_LIT_MASK;
      if ((u64)ot >= nlits || ot == (rl ^ 1u)) {
        wstk[off + qi] = w0; qi = qi + 1ULL; continue;
      }
      i8 ov = vals[ot];
      if (ov < (i8)0) {
        wstk[off + qi] = w0; qi = qi + 1ULL; break;
      }
      if (ov > (i8)0) {
        wstk[off + qi] = w0; qi = qi + 1ULL; continue;
      }
      if (ot == rl) {
        wstk[off + qi] = w0; qi = qi + 1ULL;
        kissat_assign_unit(h, l);
        break;
      }
      u64 ooff = (u64)wvec[(u64)ot << 1]; u64 osz = (u64)wvec[((u64)ot << 1) + 1ULL];
      u64 op = 0ULL;
      while (op < osz) {
        u32 ow = wstk[ooff + op];
        if ((ow & PW_BIN_FLAG) != 0u) {
          if ((ow & PW_LIT_MASK) == l) {
            wstk[ooff + op] = (rl & PW_LIT_MASK) | PW_BIN_FLAG; break;
          }
          op = op + 1ULL;
        } else { op = op + 2ULL; }
      }
      if (dn + 2ULL <= dcap) {
        scr[dn] = (ot & PW_LIT_MASK) | PW_BIN_FLAG; scr[dn + 1ULL] = 0u; dn = dn + 2ULL;
      } else {
        if (!kissat_push_watch(h, rl, (ot & PW_LIT_MASK) | PW_BIN_FLAG, 0u, 1u)) {
          h->oom = 1ULL; break;
        }
        wstk = (u32 *)h->watch_stk; off = (u64)wvec[(u64)l << 1];
      }
    } else {
      if (pi >= sz) { wstk[off + qi] = w0; qi = qi + 1ULL; break; }
      u32 cr = wstk[off + pi]; pi = pi + 1ULL;
      u64 res = kissat_sweep_substitute_arena(h, cr, l, rl);
      u32 st = (u32)(res >> 32); u32 pay = (u32)(res & 0xFFFFFFFFULL);
      wstk = (u32 *)h->watch_stk; off = (u64)wvec[(u64)l << 1];
      if (st == 0u) {
        wstk[off + qi] = w0; wstk[off + qi + 1ULL] = cr; qi = qi + 2ULL; break;
      } else if (st == 1u) {
        wstk[off + qi] = w0; wstk[off + qi + 1ULL] = cr; qi = qi + 2ULL; continue;
      } else if (st == 2u) {
        if (dn + 2ULL <= dcap) {
          scr[dn] = (pay & PW_LIT_MASK) | PW_BIN_FLAG; scr[dn + 1ULL] = 0u; dn = dn + 2ULL;
        } else {
          if (!kissat_push_watch(h, rl, (pay & PW_LIT_MASK) | PW_BIN_FLAG, 0u, 1u)) {
            h->oom = 1ULL; break;
          }
          wstk = (u32 *)h->watch_stk; off = (u64)wvec[(u64)l << 1];
        }
      } else if (st == 3u) {
        if (dn + 2ULL <= dcap) {
          scr[dn] = pay & PW_LIT_MASK; scr[dn + 1ULL] = cr; dn = dn + 2ULL;
        } else {
          if (!kissat_push_watch(h, rl, pay & PW_LIT_MASK, cr, 2u)) { h->oom = 1ULL; break; }
          wstk = (u32 *)h->watch_stk; off = (u64)wvec[(u64)l << 1];
        }
      }
    }
  }
  // -- local bugfix: (V2 WP-4) reload off after push_watch defrag before compacting tail.
  off = (u64)wvec[(u64)l << 1];
  while (pi < sz) { wstk[off + qi] = wstk[off + pi]; qi = qi + 1ULL; pi = pi + 1ULL; }
  u64 k = qi; while (k < sz) { wstk[off + k] = 0xFFFFFFFFu; k = k + 1ULL; }
  wvec[((u64)l << 1) + 1ULL] = (u32)qi;
  h->wusable = h->wusable + (sz - qi);
  u64 di = 0ULL;
  while (di < dn && h->oom == 0ULL) {
    u32 d0 = scr[di]; u32 d1 = scr[di + 1ULL]; di = di + 2ULL;
    u32 cnt = ((d0 & PW_BIN_FLAG) != 0u) ? 1u : 2u;
    if (!kissat_push_watch(h, rl, d0, d1, cnt)) { h->oom = 1ULL; break; }
  }
  return h->inconsistent == 0ULL;
}

u64 kissat_sweep_equivalence_classes(FullHdr *h, u32 nv, u32 rbit_in, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || nv > mv) { return 1ULL; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *k = scr + (1280u + (mv << 1)); u32 kmv = k[K6H_MAX_V];
  u32 *assump = k + (32u + 9u * kmv);
  u32 *k_ext = scr + (1280u + mv); u32 *eqb = (u32 *)h->work_stk2;
  u32 *part = (u32 *)h->sim_sig; u32 *cone_elim = (u32 *)h->min_clr;
  k[K6H_NEQ] = 0u;
  u32 part_n = rbit_in; u32 neq = 0u; u32 steps = (nv << 2) + 64u;
  while (part_n > 0u && steps > 0u && h->inconsistent == 0ULL && h->oom == 0ULL &&
         h->fuel > 0ULL && (u64)k[K6H_TICKS] < tick_lim) {
    steps = steps - 1u;
    if (k[K6H_STATUS] == 10u) {
      u32 dst = 0u; u32 src = 0u;
      while (src < part_n) {
        u32 end_src = src;
        while (part[end_src] != 0xFFFFFFFFu) { end_src = end_src + 1u; }
        u32 size = end_src - src;
        u32 q = dst; u32 p = src;
        while (p < end_src) {
          u32 lit = part[p]; p = p + 1u;
          if (kitten_flip_literal(h, lit)) {
            size = size - 1u;
            if (size < 2u) { break; }
          } else {
            part[q] = lit; q = q + 1u;
          }
        }
        if (size > 1u) { part[q] = 0xFFFFFFFFu; dst = q + 1u; }
        src = end_src + 1u;
      }
      part_n = dst;
      if ((u64)k[K6H_TICKS] >= tick_lim || h->fuel == 0ULL) { break; }
    }
    if (part_n == 0u) { break; }
    if (part_n <= 2u) { part_n = 0u; break; }
    u32 lit = part[part_n - 3u];
    u32 other = part[part_n - 2u];
    u32 third = (part_n == 3u) ? 0xFFFFFFFFu : part[part_n - 4u];
    if (k[K6H_STATUS] == 10u && kitten_flip_literal(h, lit)) {
      if (third == 0xFFFFFFFFu) { part_n = part_n - 3u; }
      else { part[part_n - 3u] = other; part[part_n - 2u] = 0xFFFFFFFFu; part_n = part_n - 1u; }
    } else if (k[K6H_STATUS] == 10u && kitten_flip_literal(h, other)) {
      if (third == 0xFFFFFFFFu) { part_n = part_n - 3u; }
      else { part[part_n - 2u] = 0xFFFFFFFFu; part_n = part_n - 1u; }
    } else {
      u64 rem1 = ((u64)k[K6H_TICKS] < tick_lim) ? (tick_lim - (u64)k[K6H_TICKS]) : 0ULL;
      k[K6H_NASSUMP] = 2u; assump[0] = lit ^ 1u; assump[1] = other;
      u64 d1 = kissat_sweep_solve(h, nv, rem1);
      if (d1 == 10ULL) {
        part_n = kissat_sweep_refine_partition_stack(h, nv, part_n);
        continue;
      }
      if (d1 != 20ULL) {
        if (d1 == 0ULL) { break; }
        continue;
      }
      u32 acap = k[K6H_ACAP];
      u32 c0_cnt = kitten_save_core_to_top(h, acap);
      u32 c0_off = acap - c0_cnt;
      if (c0_cnt > 0u) {
        u32 kmv_f = k[K6H_MAX_V]; u32 kmc = k[K6H_MAX_CL]; u32 knc = k[K6H_NC];
        u32 *cl_off = k + (32u + 12u * kmv_f + (kmv_f >> 1) + (kmc << 2));
        u32 *cl_sz = cl_off + kmc; u32 *arena = cl_sz + kmc + 3u * kmv_f;
        i8 *fvals = (i8 *)h->values;
        u32 fi = 0u;
        while (fi < c0_cnt) {
          u32 cid = arena[c0_off + fi];
          if (cid < knc) {
            u32 csz_raw = cl_sz[cid];
            bool learned = (csz_raw & K6_CL_LEARNED) != 0u;
            u32 sz = csz_raw & K6_CL_SZ_MASK;
            u32 off = cl_off[cid];
            bool drop = false; u32 n_zero = 0u; u32 fj = 0u;
            while (fj < sz) {
              u32 il = arena[off + fj];
              u32 gl = (k_ext[il >> 1] << 1) | (il & 1u);
              i8 fv = fvals[gl];
              if (fv > (i8)0) { drop = true; break; }
              if (fv == (i8)0) {
                n_zero = n_zero + 1u;
                if (!learned && n_zero > 1u) { drop = true; break; }
              }
              fj = fj + 1u;
            }
            if (drop) { arena[c0_off + fi] = 0xFFFFFFFFu; }
          }
          fi = fi + 1u;
        }
      }
      if ((u64)k[K6H_TICKS] >= tick_lim) { continue; }
      u64 rem2 = ((u64)k[K6H_TICKS] < tick_lim) ? (tick_lim - (u64)k[K6H_TICKS]) : 0ULL;
      k[K6H_NASSUMP] = 2u; assump[0] = lit; assump[1] = other ^ 1u;
      u64 d2 = kissat_sweep_solve(h, nv, rem2);
      if (d2 == 10ULL) {
        part_n = kissat_sweep_refine_partition_stack(h, nv, part_n);
        continue;
      }
      if (d2 != 20ULL) {
        if (d2 == 0ULL) { break; }
        continue;
      }
      u32 c1_cnt = kitten_save_core_to_top(h, c0_off);
      u32 c1_off = c0_off - c1_cnt;
      if (c1_cnt > 0u) {
        u32 kmv_f = k[K6H_MAX_V]; u32 kmc = k[K6H_MAX_CL]; u32 knc = k[K6H_NC];
        u32 *cl_off = k + (32u + 12u * kmv_f + (kmv_f >> 1) + (kmc << 2));
        u32 *cl_sz = cl_off + kmc; u32 *arena = cl_sz + kmc + 3u * kmv_f;
        i8 *fvals = (i8 *)h->values;
        u32 fi = 0u;
        while (fi < c1_cnt) {
          u32 cid = arena[c1_off + fi];
          if (cid < knc) {
            u32 csz_raw = cl_sz[cid];
            bool learned = (csz_raw & K6_CL_LEARNED) != 0u;
            u32 sz = csz_raw & K6_CL_SZ_MASK;
            u32 off = cl_off[cid];
            bool drop = false; u32 n_zero = 0u; u32 fj = 0u;
            while (fj < sz) {
              u32 il = arena[off + fj];
              u32 gl = (k_ext[il >> 1] << 1) | (il & 1u);
              i8 fv = fvals[gl];
              if (fv > (i8)0) { drop = true; break; }
              if (fv == (i8)0) {
                n_zero = n_zero + 1u;
                if (!learned && n_zero > 1u) { drop = true; break; }
              }
              fj = fj + 1u;
            }
            if (drop) { arena[c1_off + fi] = 0xFFFFFFFFu; }
          }
          fi = fi + 1u;
        }
      }
      u32 gv_l = k_ext[lit >> 1]; u32 gv_o = k_ext[other >> 1];
      u32 gl = (gv_l << 1) | (lit & 1u);
      u32 go = (gv_o << 1) | (other & 1u);
      if (!kissat_sweep_apply_core(h, c0_off, c0_cnt)) { return 20ULL; }
      u64 ab1 = kissat_new_binary_clause_raw(h, gl, go ^ 1u);
      if (ab1 == 20ULL) { return 20ULL; }
      if (ab1 == 2ULL) { h->oom = 1ULL; return 1ULL; }
      if (!kissat_sweep_apply_core(h, c1_off, c1_cnt)) { return 20ULL; }
      u64 ab2 = kissat_new_binary_clause_raw(h, gl ^ 1u, go);
      if (ab2 == 20ULL) { return 20ULL; }
      if (ab2 == 2ULL) { h->oom = 1ULL; return 1ULL; }
      u32 repr_lit = (gl < go) ? gl : go;
      u32 elim_lit = (gl < go) ? go : gl;
      u32 keep_c = (gl < go) ? lit : other;
      u32 elim_c = (gl < go) ? other : lit;
      cone_elim[elim_c >> 1] = 1u;
      if (third == 0xFFFFFFFFu) { part_n = part_n - 3u; }
      else { part[part_n - 3u] = keep_c; part[part_n - 2u] = 0xFFFFFFFFu; part_n = part_n - 1u; }
      u32 *srepr = (u32 *)h->repr; i8 *svals = (i8 *)h->values; u32 *sfl = (u32 *)h->flags;
      srepr[elim_lit] = repr_lit;
      srepr[elim_lit ^ 1u] = repr_lit ^ 1u;
      sfl[elim_lit >> 1] = sfl[elim_lit >> 1] & (~(FL_SWEEP | FL_SWEEP_INC | FL_SWEEP_INR));
      if (svals[repr_lit] == (i8)0 && svals[elim_lit] == (i8)0 &&
          (sfl[repr_lit >> 1] & FL_ACTIVE) != 0u && (sfl[elim_lit >> 1] & FL_ACTIVE) != 0u) {
        if (!kissat_sweep_substitute_literal(h, elim_lit, repr_lit)) { return 20ULL; }
        if (svals[repr_lit] == (i8)0 && svals[elim_lit] == (i8)0 &&
            (sfl[repr_lit >> 1] & FL_ACTIVE) != 0u && (sfl[elim_lit >> 1] & FL_ACTIVE) != 0u) {
          if (!kissat_sweep_substitute_literal(h, elim_lit ^ 1u, repr_lit ^ 1u)) { return 20ULL; }
        }
      }
      if ((u64)neq < h->cur_vars) {
        eqb[neq << 1] = repr_lit; eqb[(neq << 1) + 1u] = elim_lit;
        neq = neq + 1u; k[K6H_NEQ] = neq;
      }
      h->sweep_cnt = h->sweep_cnt + 1ULL;
    }
  }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}

u64 kissat_sweep_variable(FullHdr *h, u32 root_v, u64 tick_lim) {
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return 1ULL; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  k[K6H_TICKS] = 0u;
  u32 *s_repr = (u32 *)h->repr;
  if (kissat_congruence_find(s_repr, root_v << 1) != (root_v << 1)) { return 1ULL; }
  u64 pk = kissat_sweep_add_cone(h, root_v);
  u32 nv = (u32)(pk & 0xFFFFULL); u32 nc = (u32)(pk >> 16);
  u32 *cone_v = (u32 *)h->work_stk1; u32 *tmk = (u32 *)h->tarjan_mark;
  if (k[K6H_INCONS] != 0u) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    h->inconsistent = 1ULL; return 20ULL;
  }
  if (nv == 0u || nc == 0u) {
    u32 i = 0u; while (i < nv) { tmk[cone_v[i]] = 0u; i = i + 1u; }
    return 1ULL;
  }
  u32 rbit = kissat_sweep_simulate(h, nv, tick_lim);
  if (rbit == 0xFFFFFFFFu) {
    u32 acap = k[K6H_ACAP];
    u32 c_cnt = kitten_save_core_to_top(h, acap);
    kissat_sweep_apply_core(h, acap - c_cnt, c_cnt);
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
  if (h->propagated < h->trail_end && !kissat_dense_propagate(h)) { return 20ULL; }
  return (h->inconsistent != 0ULL) ? 20ULL : 1ULL;
}

void kissat_sweep_schedule_inner(FullHdr *h, u32 v) {
  u64 cv = h->cur_vars;
  if ((u64)v >= cv) { return; }
  u32 *fl = (u32 *)h->flags;
  if ((fl[v] & FL_ACTIVE) == 0u) { return; }
  u32 *gu = (u32 *)h->glue_used;
  u32 *sw_prev = (u32 *)h->tarjan_reach;
  u32 *sw_next = sw_prev + cv;
  u32 next = sw_next[v];
  if (next != 0xFFFFFFFFu) {
    u32 prev = sw_prev[v];
    sw_prev[next] = prev;
    if (prev == 0xFFFFFFFFu) { gu[SWP_GU_FIRST] = next; }
    else { sw_next[prev] = next; }
    u32 last = gu[SWP_GU_LAST];
    if (last == 0xFFFFFFFFu) { gu[SWP_GU_FIRST] = v; }
    else { sw_next[last] = v; }
    sw_prev[v] = last;
    sw_next[v] = 0xFFFFFFFFu;
    gu[SWP_GU_LAST] = v;
  } else if (gu[SWP_GU_LAST] != v) {
    u32 last = gu[SWP_GU_LAST];
    if (last == 0xFFFFFFFFu) { gu[SWP_GU_FIRST] = v; }
    else { sw_next[last] = v; }
    sw_prev[v] = last;
    sw_next[v] = 0xFFFFFFFFu;
    gu[SWP_GU_LAST] = v;
  }
}

void kissat_sweep_schedule_outer(FullHdr *h, u32 v) {
  u64 cv = h->cur_vars;
  if ((u64)v >= cv) { return; }
  u32 *gu = (u32 *)h->glue_used;
  u32 *sw_prev = (u32 *)h->tarjan_reach;
  u32 *sw_next = sw_prev + cv;
  u32 first = gu[SWP_GU_FIRST];
  if (first == 0xFFFFFFFFu) { gu[SWP_GU_LAST] = v; }
  else { sw_prev[first] = v; }
  sw_prev[v] = 0xFFFFFFFFu;
  sw_next[v] = first;
  gu[SWP_GU_FIRST] = v;
}

u32 kissat_sweep_next_scheduled(FullHdr *h) {
  u32 *gu = (u32 *)h->glue_used;
  u32 res = gu[SWP_GU_LAST];
  if (res == 0xFFFFFFFFu) { return 0xFFFFFFFFu; }
  u64 cv = h->cur_vars;
  u32 *sw_prev = (u32 *)h->tarjan_reach;
  u32 *sw_next = sw_prev + cv;
  u32 prev = sw_prev[res];
  sw_prev[res] = 0xFFFFFFFFu;
  if (prev == 0xFFFFFFFFu) { gu[SWP_GU_FIRST] = 0xFFFFFFFFu; }
  else { sw_next[prev] = 0xFFFFFFFFu; }
  gu[SWP_GU_LAST] = prev;
  return res;
}

u32 kissat_sweep_collect_candidates(FullHdr *h) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL) { return 0u; }
  u32 *gu = (u32 *)h->glue_used;
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u64 max_occ = (u64)(1024u << comp);
  bool inc_flag = (gu[SWP_GU_INCOMPLETE] != 0u);
  u32 *sw_prev = (u32 *)h->tarjan_reach;
  u32 *sw_next = sw_prev + cv;
  u32 *cands = (u32 *)h->work_stk1;
  u32 *deg = (u32 *)h->work_stk2;
  u32 *tmp_sw = (u32 *)h->wsort;
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values;
  u32 nc = 0u; u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) {
      if (inc_flag && (fl[v] & FL_SWEEP) == 0u) { v = v + 1ULL; continue; }
      if (sw_prev[v] != 0xFFFFFFFFu || sw_next[v] != 0xFFFFFFFFu || gu[SWP_GU_FIRST] == (u32)v) {
        v = v + 1ULL; continue;
      }
      u64 dp = kissat_count_occurrences(h, (u32)(v << 1), max_occ);
      u64 dn = kissat_count_occurrences(h, (u32)((v << 1) | 1ULL), max_occ);
      if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
        u64 d = dp + dn;
        deg[v] = (d > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : (u32)d;
        cands[nc] = (u32)v; nc = nc + 1u;
      } else {
        fl[v] = fl[v] & (~FL_SWEEP);
      }
    }
    v = v + 1ULL;
  }
  if (nc < 2u) { return nc; }

  u32 w = 1u;
  while (w < nc) {
    u32 lo = 0u;
    while (lo < nc) {
      u32 mid = lo + w;
      if (mid > nc) { mid = nc; }
      u32 hi = mid + w;
      if (hi > nc) { hi = nc; }
      u32 li = lo; u32 ri = mid; u32 oi = lo;
      while (li < mid && ri < hi) {
        u32 lv = cands[li]; u32 rv = cands[ri];
        if (deg[lv] <= deg[rv]) {
          tmp_sw[oi] = lv; li = li + 1u;
        } else {
          tmp_sw[oi] = rv; ri = ri + 1u;
        }
        oi = oi + 1u;
      }
      while (li < mid) { tmp_sw[oi] = cands[li]; li = li + 1u; oi = oi + 1u; }
      while (ri < hi) { tmp_sw[oi] = cands[ri]; ri = ri + 1u; oi = oi + 1u; }
      lo = lo + (w << 1);
    }
    u32 ci = 0u;
    while (ci < nc) { cands[ci] = tmp_sw[ci]; ci = ci + 1u; }
    w = w << 1;
  }
  return nc;
}

u64 kissat_sweep_variables(FullHdr *h, u64 budget, u64 tick_lim) {
  u32 *gu = (u32 *)h->glue_used;
  gu[0] = 0u; gu[1] = 0u; gu[2] = 0u; gu[3] = 0u; gu[4] = 0u;
  gu[33] = 0xFFFFFFFFu;
  gu[SWP_GU_SWEPT] = 0u;
  gu[SWP_GU_FIRST] = 0xFFFFFFFFu;
  gu[SWP_GU_LAST] = 0xFFFFFFFFu;
  u32 mv = (u32)kitten_max_vars(h->scratch_cap);
  if (mv == 0u || budget == 0ULL || tick_lim == 0ULL) { return 1ULL; }
  if (!kissat_dense_propagate(h)) { return 20ULL; }
  u64 cv = h->cur_vars;
  if (cv == 0ULL) { return 1ULL; }
  u32 *fl = (u32 *)h->flags; i8 *vals = (i8 *)h->values;
  u32 comp = gu[SWP_GU_COMPLETED];
  if (comp > 5u) { comp = 5u; }
  u64 max_occ = (u64)(1024u << comp);
  u32 *sw_prev = (u32 *)h->tarjan_reach;
  u32 *sw_next = sw_prev + cv;
  u64 vi = 0ULL;
  while (vi < cv) { sw_prev[vi] = 0xFFFFFFFFu; sw_next[vi] = 0xFFFFFFFFu; vi = vi + 1ULL; }
  u64 ub_sw = (((h->max_vars + 1ULL) << 2) + 7ULL) & (~7ULL);
  u32 *swp_sched = (u32 *)(h->arena - ub_sw);
  u32 slen = gu[SWP_GU_SCHED_LEN];
  u32 si = 0u;
  while (si < slen) {
    u32 v = swp_sched[si];
    if ((u64)v < cv && (fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) {
      if (sw_prev[v] == 0xFFFFFFFFu && sw_next[v] == 0xFFFFFFFFu && gu[SWP_GU_FIRST] != v) {
        u64 dp = kissat_count_occurrences(h, v << 1, max_occ);
        u64 dn = kissat_count_occurrences(h, (v << 1) | 1u, max_occ);
        if (dp > 0ULL && dn > 0ULL && dp <= max_occ && dn <= max_occ) {
          kissat_sweep_schedule_inner(h, v);
        } else {
          fl[v] = fl[v] & (~FL_SWEEP);
        }
      }
    }
    si = si + 1u;
  }
  gu[SWP_GU_SCHED_LEN] = 0u;
  u32 nc = kissat_sweep_collect_candidates(h);
  u32 *cands = (u32 *)h->work_stk1;
  si = 0u;
  while (si < nc) {
    kissat_sweep_schedule_outer(h, cands[si]);
    si = si + 1u;
  }
  u64 inc_cnt = 0ULL; u64 iv = 0ULL;
  while (iv < cv) {
    if ((fl[iv] & (FL_ACTIVE | FL_SWEEP)) == (FL_ACTIVE | FL_SWEEP)) {
      inc_cnt = inc_cnt + 1ULL; break;
    }
    iv = iv + 1ULL;
  }
  if (inc_cnt == 0ULL) {
    if (gu[SWP_GU_INCOMPLETE] != 0u && gu[SWP_GU_COMPLETED] < 0xFFFFFFFFu) {
      gu[SWP_GU_COMPLETED] = gu[SWP_GU_COMPLETED] + 1u;
    }
    u32 cur_s = gu[SWP_GU_FIRST];
    while (cur_s != 0xFFFFFFFFu) {
      u32 nxt_s = sw_next[cur_s];
      fl[cur_s] = fl[cur_s] | FL_SWEEP;
      cur_s = nxt_s;
    }
    gu[SWP_GU_INCOMPLETE] = 1u;
  }
  u32 *rp_arr = (u32 *)h->repr;
  u64 nlits_sw = cv << 1;
  u64 ri_sw = 0ULL;
  while (ri_sw < nlits_sw) { rp_arr[ri_sw] = (u32)ri_sw; ri_sw = ri_sw + 1ULL; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv << 1));
  u32 *eqb = (u32 *)h->work_stk2;
  u64 tlim_u = (tick_lim > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : tick_lim;
  u64 tot_ticks = 0ULL;
  u64 swept_cnt = 0ULL;
  while (gu[SWP_GU_LAST] != 0xFFFFFFFFu && swept_cnt < (cv << 2) + 64ULL &&
         tot_ticks <= tlim_u &&
         h->oom == 0ULL && h->fuel > 0ULL && h->inconsistent == 0ULL) {
    u32 v = kissat_sweep_next_scheduled(h);
    if (v == 0xFFFFFFFFu) { break; }
    fl[v] = fl[v] & (~FL_SWEEP);
    if ((fl[v] & FL_ACTIVE) == 0u || vals[v << 1] != (i8)0) { continue; }
    k[K6H_TICKS] = 0u;
    swept_cnt = swept_cnt + 1ULL;
    u64 sw0 = h->sweep_cnt;
    u64 v_rem = (tot_ticks < tlim_u) ? (tlim_u - tot_ticks) : 0ULL;
    if (kissat_sweep_variable(h, v, v_rem) == 20ULL) { return 20ULL; }
    if (h->propagated < h->trail_end && !kissat_dense_propagate(h)) { return 20ULL; }
    tot_ticks = tot_ticks + (u64)k[K6H_TICKS];
    if (h->sweep_cnt > sw0) {
      u32 neq = k[K6H_NEQ]; u32 ei = 0u;
      while (ei < neq && (u64)ei < cv) {
        u32 lit = eqb[ei << 1];
        if ((u64)lit < nlits_sw) {
          u32 rv = kissat_congruence_find(rp_arr, lit) >> 1;
          if ((u64)rv < cv && (fl[rv] & FL_ACTIVE) != 0u && vals[rv << 1] == (i8)0) {
            kissat_sweep_schedule_inner(h, rv);
          }
        }
        ei = ei + 1u;
      }
    }
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  u32 nsched = 0u;
  u32 cur_s = gu[SWP_GU_FIRST];
  while (cur_s != 0xFFFFFFFFu && (u64)nsched <= h->max_vars) {
    u32 nxt_s = sw_next[cur_s];
    if ((fl[cur_s] & FL_ACTIVE) != 0u && vals[cur_s << 1] == (i8)0) {
      swp_sched[nsched] = cur_s;
      nsched = nsched + 1u;
    }
    cur_s = nxt_s;
  }
  gu[SWP_GU_SCHED_LEN] = nsched;
  u64 inc_after = 0ULL; iv = 0ULL;
  while (iv < cv) {
    if ((fl[iv] & (FL_ACTIVE | FL_SWEEP)) == (FL_ACTIVE | FL_SWEEP)) {
      inc_after = inc_after + 1ULL; break;
    }
    iv = iv + 1ULL;
  }
  if (inc_after == 0ULL) {
    gu[SWP_GU_INCOMPLETE] = 0u;
    if (gu[SWP_GU_COMPLETED] < 0xFFFFFFFFu) {
      gu[SWP_GU_COMPLETED] = gu[SWP_GU_COMPLETED] + 1u;
    }
  } else {
    gu[SWP_GU_INCOMPLETE] = 1u;
  }
  gu[SWP_GU_SWEPT] = (swept_cnt > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : (u32)swept_cnt;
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
