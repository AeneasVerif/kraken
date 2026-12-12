/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Verified `SBVA` 3-Hop Structured Bounded Variable Addition (`Vibesat.Sbva.Src`)

Pure-C0 3-hop VIG incidence-tiebreak BVA extension (`8` functions):
- `vibesat_sbva_vig3_hop1_lit`: 1-hop degree-weighted VIG neighbor accumulation helper.
- `vibesat_sbva_vig3_hop2_lit`: 2-hop VIG neighbor accumulation helper.
- `vibesat_sbva_vig3_build`: populates bounded 2-hop degree-weighted Variable Incidence Graph
  (VIG) scores from seed literal `f0` into scratch buffer `work_stk2`.
- `vibesat_sbva_vig3_eval`: read-only 3-hop VIG incidence score evaluation for candidate `cand`.
- `vibesat_sbva_scan_candidates`: wraps `kissat_factor_scan_candidates` with 3-hop VIG
  structural tie-breaking when multiple candidates achieve equal clause-match count `max_cc ≥ 2`.
- `vibesat_sbva_try_literal`: SBVA candidate-elimination loop mirroring `kissat_factor_try_literal`
  with `vibesat_sbva_scan_candidates` and an explicit `vals[l] > 0` satisfied-clause filter
  (proved in `Vibesat.Sbva.ProofsTryLit`).
- `vibesat_sbva_factor`: `kissat_factor` mirror using `vibesat_sbva_try_literal` and score zeroing
  without VSIDS `kissat_bubble_down` (transported over `Kissat.Proofs.Factor.kissat_factor_wp` via
  1-symbol call rename + `drop_bubble_down`).
- `vibesat_sbva_preprocess`: level-0 sparse-mode SBVA preprocessing pass (`enter_dense_mode` →
  `vibesat_sbva_factor` → `leave_dense_mode`) preserving `SearchSparseInv` / `ExtUnsatSound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Sbva.Src

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! (postlude := false) sbva "
#include \"kissat_internal.h\"

extern u32 kissat_factor_steps_cap(u64 cap);
extern void kissat_factor_connect_clauses(FullHdr *h);
extern void kissat_factor_flush_large(FullHdr *h);
extern void kissat_factor_heap_up(u32 *hp, u32 *ps, u32 *deg, u32 p);
extern void kissat_factor_heap_down(u32 *hp, u32 *ps, u32 *deg, u32 p, u32 n);
extern u32 kissat_factor_scan_candidates(FullHdr *h, u32 row_off, u32 cur_qn, u64 init_lits);
extern u32 kissat_factor_pick_candidate(FullHdr *h, u32 ncntd, u32 f0);
extern u32 kissat_factor_filter_row(FullHdr *h, u32 row_off, u32 nrow_off, u32 par_off,
                                    u32 cur_qn, u32 best_lit);
extern bool kissat_factor_commit(FullHdr *h, u32 best_k);
extern u32 kissat_factor_update_literal(FullHdr *h, u32 *fheap, u32 *fpos,
                                        u32 *deg, u64 cur_nl, u64 hsz_tl);
extern u64 kissat_ext_get64(FullHdr *h, u64 idx);
extern void kissat_ext_set64(FullHdr *h, u64 idx, u64 val);
extern bool kissat_enter_dense_mode_extended(FullHdr *h, bool connect_large);
extern u64 kissat_resume_sparse_nosort(FullHdr *h);

u32 vibesat_sbva_vig3_hop1_lit(FullHdr *h, u32 sl, u32 v0, u32 n1) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars || (u64)sl >= (cv << 1)) { return n1; }
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *deg = (u32 *)h->repr;
  u32 *w2 = (u32 *)h->work_stk2;
  u64 alen = h->arena_len;
  u64 wlen = h->wlen;
  u64 off = (u64)wvec[(u64)sl << 1];
  u64 wsz = (u64)wvec[((u64)sl << 1) + 1ULL];
  if (off > wlen || wsz > wlen - off) { return n1; }
  u64 lim = (wsz < 16ULL) ? wsz : 16ULL;
  u64 wi = 0ULL;
  while (wi < lim) {
    u32 w0 = wstk[off + wi];
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 u = (w0 & PW_LIT_MASK) >> 1;
      if ((u64)u < cv && u != v0) {
        u64 u2 = (u64)u << 1;
        u64 dv = (u64)deg[u2] + (u64)deg[u2 + 1ULL] + 1ULL;
        u32 add = (u32)(65536ULL / dv);
        if (w2[u] == 0u && n1 < 16u && (u64)n1 < cv) {
          w2[cv + (u64)n1] = u;
          n1 = n1 + 1u;
        }
        u32 cur_s = w2[u];
        w2[u] = (cur_s > 0x3FFFFFFFu - add) ? 0x3FFFFFFFu : (cur_s + add);
      }
    } else if ((u64)w0 + 3ULL <= alen) {
      u32 hdr = ar[w0];
      u32 csz = ar[(u64)w0 + 2ULL];
      if ((hdr & (PH_GARB | PH_RED)) == 0u && csz >= 2u && csz <= 8u &&
          (u64)w0 + 3ULL + (u64)csz <= alen) {
        u32 j = 0u;
        while (j < csz) {
          u32 u = ar[(u64)w0 + 3ULL + (u64)j] >> 1;
          if ((u64)u < cv && u != v0) {
            u64 u2 = (u64)u << 1;
            u64 dv = (u64)deg[u2] + (u64)deg[u2 + 1ULL] + 1ULL;
            u32 add = (u32)(65536ULL / (dv * (u64)csz));
            if (add == 0u) { add = 1u; }
            if (w2[u] == 0u && n1 < 16u && (u64)n1 < cv) {
              w2[cv + (u64)n1] = u;
              n1 = n1 + 1u;
            }
            u32 cur_s = w2[u];
            w2[u] = (cur_s > 0x3FFFFFFFu - add) ? 0x3FFFFFFFu : (cur_s + add);
          }
          j = j + 1u;
        }
      }
    }
    wi = wi + 1ULL;
  }
  return n1;
}

void vibesat_sbva_vig3_hop2_lit(FullHdr *h, u32 l1, u32 v0, u32 v1, u32 w1) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars || (u64)l1 >= (cv << 1)) { return; }
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *deg = (u32 *)h->repr;
  u32 *w2 = (u32 *)h->work_stk2;
  u64 alen = h->arena_len;
  u64 wlen = h->wlen;
  u64 off = (u64)wvec[(u64)l1 << 1];
  u64 wsz = (u64)wvec[((u64)l1 << 1) + 1ULL];
  if (off > wlen || wsz > wlen - off) { return; }
  u64 lim = (wsz < 8ULL) ? wsz : 8ULL;
  u64 wi = 0ULL;
  while (wi < lim) {
    u32 w0 = wstk[off + wi];
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 u = (w0 & PW_LIT_MASK) >> 1;
      if ((u64)u < cv && u != v0 && u != v1) {
        u64 u2 = (u64)u << 1;
        u64 dv = (u64)deg[u2] + (u64)deg[u2 + 1ULL] + 1ULL;
        u32 add = (u32)((u64)w1 / dv);
        u32 cur_s = w2[u];
        w2[u] = (cur_s > 0x3FFFFFFFu - add) ? 0x3FFFFFFFu : (cur_s + add);
      }
    } else if ((u64)w0 + 3ULL <= alen) {
      u32 hdr = ar[w0];
      u32 csz = ar[(u64)w0 + 2ULL];
      if ((hdr & (PH_GARB | PH_RED)) == 0u && csz >= 2u && csz <= 8u &&
          (u64)w0 + 3ULL + (u64)csz <= alen) {
        u32 j = 0u;
        while (j < csz) {
          u32 u = ar[(u64)w0 + 3ULL + (u64)j] >> 1;
          if ((u64)u < cv && u != v0 && u != v1) {
            u64 u2 = (u64)u << 1;
            u64 dv = (u64)deg[u2] + (u64)deg[u2 + 1ULL] + 1ULL;
            u32 add = (u32)((u64)w1 / (dv * (u64)csz));
            u32 cur_s = w2[u];
            w2[u] = (cur_s > 0x3FFFFFFFu - add) ? 0x3FFFFFFFu : (cur_s + add);
          }
          j = j + 1u;
        }
      }
    }
    wi = wi + 1ULL;
  }
}

u32 vibesat_sbva_vig3_build(FullHdr *h, u32 f0) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars || (u64)f0 >= (cv << 1)) { return 0u; }
  u32 *w2 = (u32 *)h->work_stk2;
  u64 vi = 0ULL;
  while (vi < cv) {
    w2[vi] = 0u;
    vi = vi + 1ULL;
  }
  u32 v0 = f0 >> 1;
  u32 n1 = vibesat_sbva_vig3_hop1_lit(h, f0, v0, 0u);
  n1 = vibesat_sbva_vig3_hop1_lit(h, f0 ^ 1u, v0, n1);
  if (n1 > 16u) { n1 = 16u; }
  if ((u64)n1 > cv) { n1 = (u32)cv; }
  u32 hi = 0u;
  while (hi < n1) {
    u32 v1 = w2[cv + (u64)hi];
    if ((u64)v1 < cv) {
      u32 w1 = w2[v1] >> 2;
      if (w1 > 0u) {
        u32 l1p = v1 << 1;
        vibesat_sbva_vig3_hop2_lit(h, l1p, v0, v1, w1);
        vibesat_sbva_vig3_hop2_lit(h, l1p + 1u, v0, v1, w1);
      }
    }
    hi = hi + 1u;
  }
  return n1;
}

u32 vibesat_sbva_vig3_eval(FullHdr *h, u32 cand) {
  u64 cv = h->cur_vars;
  if (cv == 0ULL || cv > h->max_vars || (u64)cand >= (cv << 1)) { return 0u; }
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *w2 = (u32 *)h->work_stk2;
  u64 alen = h->arena_len;
  u64 wlen = h->wlen;
  u32 vc = cand >> 1;
  u32 base = w2[vc];
  u32 acc = (base > 0x0FFFFFFFu) ? 0x3FFFFFFFu : (base << 2);
  u64 off = (u64)wvec[(u64)cand << 1];
  u64 wsz = (u64)wvec[((u64)cand << 1) + 1ULL];
  if (off <= wlen && wsz <= wlen - off) {
    u64 lim = (wsz < 16ULL) ? wsz : 16ULL;
    u64 wi = 0ULL;
    while (wi < lim) {
      u32 w0 = wstk[off + wi];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 u = (w0 & PW_LIT_MASK) >> 1;
        if ((u64)u < cv && u != vc) {
          u32 add = w2[u];
          acc = (acc > 0x7FFFFFFFu - add) ? 0x7FFFFFFFu : (acc + add);
        }
      } else if ((u64)w0 + 3ULL <= alen) {
        u32 hdr = ar[w0];
        u32 csz = ar[(u64)w0 + 2ULL];
        if ((hdr & (PH_GARB | PH_RED)) == 0u && csz >= 2u && csz <= 8u &&
            (u64)w0 + 3ULL + (u64)csz <= alen) {
          u32 j = 0u;
          while (j < csz) {
            u32 u = ar[(u64)w0 + 3ULL + (u64)j] >> 1;
            if ((u64)u < cv && u != vc) {
              u32 add = w2[u];
              acc = (acc > 0x7FFFFFFFu - add) ? 0x7FFFFFFFu : (acc + add);
            }
            j = j + 1u;
          }
        }
      }
      wi = wi + 1ULL;
    }
  }
  return acc;
}

u32 vibesat_sbva_scan_candidates(FullHdr *h, u32 row_off, u32 cur_qn, u64 init_lits) {
  u32 ncntd = kissat_factor_scan_candidates(h, row_off, cur_qn, init_lits);
  if (ncntd <= 1u || h->scratch_cap == 0ULL || h->cur_vars == 0ULL) {
    return ncntd;
  }
  u32 *cnt = (u32 *)h->wsort;
  u32 *cntd = (u32 *)h->work_stk1;
  u32 *deg = (u32 *)h->repr;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 best_c = 0u;
  u32 ties = 0u;
  u32 ci = 0u;
  while (ci < ncntd) {
    u32 clit = cntd[ci];
    u32 cc = cnt[clit];
    if (cc > best_c) {
      best_c = cc;
      ties = 1u;
    } else if (cc == best_c && cc >= 2u) {
      ties = ties + 1u;
    }
    ci = ci + 1u;
  }
  if (best_c < 2u || ties <= 1u) { return ncntd; }
  u32 f0 = scr[0];
  if ((u64)f0 >= (h->cur_vars << 1)) { return ncntd; }
  vibesat_sbva_vig3_build(h, f0);
  u32 best_lit = 0xFFFFFFFFu;
  u32 best_vig = 0u;
  u32 best_deg = 0u;
  ci = 0u;
  while (ci < ncntd) {
    u32 clit = cntd[ci];
    if (cnt[clit] == best_c) {
      u32 vs = vibesat_sbva_vig3_eval(h, clit);
      u32 dg = deg[clit];
      if (best_lit == 0xFFFFFFFFu || vs > best_vig ||
          (vs == best_vig && dg > best_deg)) {
        best_lit = clit;
        best_vig = vs;
        best_deg = dg;
      }
    }
    ci = ci + 1u;
  }
  if (best_lit == 0xFFFFFFFFu) { return ncntd; }
  ci = 0u;
  while (ci < ncntd) {
    cnt[cntd[ci]] = 0u;
    ci = ci + 1u;
  }
  cnt[best_lit] = best_c;
  cntd[0] = best_lit;
  return 1u;
}

bool vibesat_sbva_try_literal(FullHdr *h, u32 f0, u64 init_cv) {
  u64 cap = h->scratch_cap;
  u32 sc = kissat_factor_steps_cap(cap);
  if (h->cur_vars >= h->max_vars || sc == 0u) { return false; }
  i8 *vals = (i8 *)h->values;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *arena = (u32 *)h->arena;
  u8 *counted = (u8 *)h->lit_mark;
  u32 *scr = (u32 *)h->scratch_buf;
  if (vals[f0] != (i8)0) { return false; }
  u64 init_lits = (init_cv <= h->cur_vars) ? (init_cv << 1) : (h->cur_vars << 1);
  u32 hdr_sz = sc << 2;
  u32 row0_max = (u32)((cap - (u64)hdr_sz) / 3ULL);
  if (row0_max < 2u) { return false; }
  u64 off0 = (u64)wvec[(u64)f0 << 1];
  u64 sz0 = (u64)wvec[((u64)f0 << 1) + 1ULL];
  u64 wi = 0ULL;
  u32 r0n = 0u;
  u64 r0_ticks = 0ULL;
  while (wi < sz0 && r0n < row0_max) {
    u32 w0 = wstk[off0 + wi]; wi = wi + 1ULL;
    r0_ticks = r0_ticks + 1ULL;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      scr[hdr_sz + r0n] = w0;
      r0n = r0n + 1u;
    } else {
      u32 cr = w0;
      u32 csz = arena[(u64)cr + 2ULL];
      u32 cfl = arena[(u64)cr];
      if ((cfl & (PH_GARB | PH_RED)) == 0u && csz >= 3u && csz <= 5u) {
        u32 j = 0u; bool has_f0 = false; bool sat = false;
        while (j < csz) {
          u32 l = arena[(u64)cr + 3ULL + (u64)j];
          if (vals[l] > (i8)0) { sat = true; break; }
          if (l == f0) { has_f0 = true; }
          j = j + 1u;
        }
        if (!sat && has_f0) {
          scr[hdr_sz + r0n] = cr;
          r0n = r0n + 1u;
        }
      }
    }
  }
  h->ant_sz = (h->ant_sz > r0_ticks) ? (h->ant_sz - r0_ticks) : 0ULL;
  if (r0n < 2u) { return false; }
  u64 elim_bound = h->elim_bound;
  scr[0] = f0;
  scr[sc] = hdr_sz;
  scr[2u * sc] = r0n;
  scr[3u * sc] = hdr_sz;
  u32 bump = hdr_sz + r0n;
  counted[f0] = (u8)1;
  u32 step = 1u;
  u32 cur_qn = r0n;
  u32 best_k = 0u;
  u64 best_red = 0ULL;
  while (step < sc && cur_qn >= 2u && h->ant_sz > 0ULL) {
    u32 row_off = scr[sc + step - 1u];
    u32 ncntd = vibesat_sbva_scan_candidates(h, row_off, cur_qn, init_lits);
    u32 best_lit = kissat_factor_pick_candidate(h, ncntd, f0);
    if (best_lit == 0xFFFFFFFFu || h->ant_sz == 0ULL) { break; }
    u32 rem = (u32)(cap - (u64)bump);
    u32 max_new = rem >> 1;
    if (max_new > cur_qn) { max_new = cur_qn; }
    if (max_new < 2u) { break; }
    u32 nrow_off = bump;
    u32 par_off = bump + max_new;
    counted[best_lit] = (u8)1;
    cur_qn = kissat_factor_filter_row(h, row_off, nrow_off, par_off, cur_qn, best_lit);
    if (cur_qn < 2u) { counted[best_lit] = (u8)0; break; }
    scr[step] = best_lit;
    scr[sc + step] = nrow_off;
    scr[2u * sc + step] = cur_qn;
    scr[3u * sc + step] = par_off;
    bump = par_off + cur_qn;
    step = step + 1u;
    u64 dm = (u64)step;
    u64 mn = (u64)cur_qn;
    u64 prod = dm * mn;
    u64 sum = dm + mn;
    if (prod > sum) {
      u64 red = prod - sum;
      if (red > elim_bound && red > best_red) {
        best_red = red;
        best_k = step - 1u;
      }
    }
  }
  u32 ci = 0u;
  while (ci < step) {
    counted[scr[ci]] = (u8)0;
    ci = ci + 1u;
  }
  if (best_k == 0u) { return false; }
  h->res_sz = (u64)best_k;
  return kissat_factor_commit(h, best_k);
}

u64 vibesat_sbva_factor(FullHdr *h, u64 budget) {
  u32 sc = kissat_factor_steps_cap(h->scratch_cap);
  if (h->cur_vars >= h->max_vars || sc == 0u || budget == 0ULL) {
    return 1ULL;
  }
  kissat_factor_connect_clauses(h);
  if (h->oom != 0ULL) {
    kissat_factor_flush_large(h);
    return 1ULL;
  }
  h->ant_sz = budget;
  u64 init_cv = h->cur_vars;
  u64 max_nl = h->max_vars << 1;
  u32 *tmark = (u32 *)h->wsort;
  u32 *fheap = (u32 *)h->tarjan_mark;
  u32 *fpos = (u32 *)h->tarjan_reach;
  u32 *fl = (u32 *)h->flags;
  u32 *deg = (u32 *)h->repr;
  i8 *vals = (i8 *)h->values;
  u64 zi = 0ULL;
  while (zi < max_nl) {
    tmark[zi] = 0u; fheap[zi] = 0u; fpos[zi] = 0xFFFFFFFFu;
    zi = zi + 1ULL;
  }
  u32 hsz = 0u;
  u64 v = 0ULL;
  while (v < init_cv) {
    if ((fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) {
      u32 pl = (u32)(v << 1);
      u32 nl = pl | 1u;
      if ((fl[v] & FL_FACT_P) != 0u) {
        if (deg[pl] > 1u) {
          fheap[hsz] = pl; fpos[pl] = hsz; kissat_factor_heap_up(fheap, fpos, deg, hsz);
          hsz = hsz + 1u;
        }
      }
      if ((fl[v] & FL_FACT_N) != 0u) {
        if (deg[nl] > 1u) {
          fheap[hsz] = nl; fpos[nl] = hsz; kissat_factor_heap_up(fheap, fpos, deg, hsz);
          hsz = hsz + 1u;
        }
      }
    }
    v = v + 1ULL;
  }
  while (hsz > 0u && h->cur_vars < h->max_vars && h->ant_sz > 0ULL && h->oom == 0ULL) {
    u32 f0 = fheap[0];
    hsz = hsz - 1u;
    fpos[f0] = 0xFFFFFFFFu;
    if (hsz > 0u) {
      fheap[0] = fheap[hsz];
      fpos[fheap[0]] = 0u;
      kissat_factor_heap_down(fheap, fpos, deg, 0u, hsz);
    }
    u32 fv = f0 >> 1;
    u32 fbit = ((f0 & 1u) != 0u) ? FL_FACT_N : FL_FACT_P;
    if ((fl[fv] & FL_ACTIVE) == 0u) { continue; }
    if ((fl[fv] & fbit) == 0u) { continue; }
    if (vals[f0] != (i8)0) { continue; }
    fl[fv] = fl[fv] & (~fbit);
    if (deg[f0] <= 1u) { continue; }
    if (vibesat_sbva_try_literal(h, f0, init_cv)) {
      u32 *scr_b = (u32 *)h->scratch_buf;
      u32 *ar_b = (u32 *)h->arena;
      u32 sc_b = kissat_factor_steps_cap(h->scratch_cap);
      u32 bk = (u32)h->res_sz;
      u64 cur_nl = h->cur_vars << 1;
      u8 *tmk = (u8 *)h->lit_mark;
      u32 *tlits = (u32 *)h->work_stk2;
      u64 nt = 0ULL;
      u32 qs_idx = bk + 1u;
      while (qs_idx > 0u) {
        qs_idx = qs_idx - 1u;
        u32 factor = scr_b[qs_idx];
        u32 fneg = factor ^ 1u;
        if ((u64)factor < cur_nl && tmk[factor] == (u8)0 && nt < cur_nl) {
          tmk[factor] = (u8)1; tlits[nt] = factor; nt = nt + 1ULL;
        }
        if ((u64)fneg < cur_nl && tmk[fneg] == (u8)0 && nt < cur_nl) {
          tmk[fneg] = (u8)1; tlits[nt] = fneg; nt = nt + 1ULL;
        }
        u32 ro = scr_b[sc_b + qs_idx];
        u32 qn = scr_b[2u * sc_b + qs_idx];
        u32 qi = 0u;
        while (qi < qn) {
          u32 cw = scr_b[ro + qi];
          if ((cw & PW_BIN_FLAG) != 0u) {
            u32 ol = cw & PW_LIT_MASK;
            if ((u64)ol < cur_nl && tmk[ol] == (u8)0 && nt < cur_nl) {
              tmk[ol] = (u8)1; tlits[nt] = ol; nt = nt + 1ULL;
            }
          } else {
            u32 csz = ar_b[(u64)cw + 2ULL];
            u32 lj = 0u;
            while (lj < csz) {
              u32 l = ar_b[(u64)cw + 3ULL + (u64)lj];
              if (l != factor && (u64)l < cur_nl && tmk[l] == (u8)0 && nt < cur_nl) {
                tmk[l] = (u8)1; tlits[nt] = l; nt = nt + 1ULL;
              }
              lj = lj + 1u;
            }
          }
          qi = qi + 1u;
        }
      }
      u64 ui = 0ULL;
      while (ui < nt) {
        tmk[tlits[ui]] = (u8)0;
        ui = ui + 1ULL;
      }
      ui = 0ULL;
      while (ui < nt) {
        hsz = kissat_factor_update_literal(h, fheap, fpos, deg, cur_nl,
          ((u64)hsz << 32) | (u64)tlits[ui]);
        ui = ui + 1ULL;
      }
    }
  }
  u64 end_nlits = h->cur_vars << 1;
  u64 ci = 0ULL;
  while (ci < end_nlits) {
    fheap[ci] = 0u; fpos[ci] = 0u;
    ci = ci + 1ULL;
  }
  {
    u64 *sc = (u64 *)h->score;
    u64 fi = h->cur_vars;
    while (fi > init_cv) {
      fi = fi - 1ULL;
      if (sc[fi] != 0ULL) {
        sc[fi] = 0ULL;
      }
    }
  }
  {
    u64 cv = h->cur_vars;
    u32 *qn = (u32 *)h->q_next;
    u32 *qs = (u32 *)h->q_stamp;
    u64 p = h->q_first;
    u64 s = 0ULL;
    while (p < cv && s < cv) {
      s = s + 1ULL;
      qs[p] = (u32)s;
      p = (u64)qn[p];
    }
    h->q_cur_stamp = s;
    h->q_search_idx = h->q_last;
    h->q_search_stamp = s;
  }
  if (hsz == 0u && h->oom == 0ULL && h->inconsistent == 0ULL) {
    kissat_ext_set64(h, FCT_GU_LAST, kissat_ext_get64(h, FCT_GU_MARKED));
  }
  kissat_factor_flush_large(h);
  return 1ULL;
}

u64 vibesat_sbva_preprocess(FullHdr *h, u64 budget) {
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->cur_level != 0ULL || h->dense_mode != 0ULL) { return 1ULL; }
  if (h->cur_vars >= h->max_vars || budget == 0ULL) { return 1ULL; }
  if (kissat_enter_dense_mode_extended(h, false)) {
    u64 cv = h->cur_vars;
    u32 *fl = (u32 *)h->flags;
    i8 *vals = (i8 *)h->values;
    u64 v = 0ULL;
    while (v < cv) {
      if ((fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) {
        fl[v] = fl[v] | FL_FACT_P | FL_FACT_N;
      }
      v = v + 1ULL;
    }
    vibesat_sbva_factor(h, budget);
    if (kissat_resume_sparse_nosort(h) == 20ULL) { return 20ULL; }
  } else if (h->inconsistent != 0ULL) {
    return 20ULL;
  }
  return 1ULL;
}
"

end

public section

kissat_src_postlude! sbva

end

end LeanQbe.T.Examples.Vibesat.Sbva.Src
