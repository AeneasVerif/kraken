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
# Kissat C0 ProbSAT Local Search, Warmup & Rephasing (`Src/Walk.lean`)

Mirrors upstream `kissat/src/walk.c, warmup.c, rephase.c` (`13` live functions, DAG level `L3`):
- `kissat_walk_fit_cbval` (R4: `kissat_walk_fit_cbval`)
- `kissat_walk_effort` (R4: `kissat_walk_effort`)
- `kissat_walk_init_values` (R4: `kissat_walk_init_values`)
- `kissat_walk_collect_clauses` (R4: `kissat_walk_collect_clauses`)
- `kissat_walk_connect_occurrences` (R4: `kissat_walk_connect_occurrences`)
- `kissat_walk_break_value` (R4: `kissat_walk_break_value`)
- `kissat_walk_pick_literal` (R4: `kissat_walk_pick_literal`)
- `kissat_walk_flip_literal` (R4: `kissat_walk_flip_literal`)
- `kissat_walk_save_minimum` (R4: `kissat_walk_save_minimum`)
- `kissat_walk_run` (R4: `kissat_walk_run`)
- `kissat_warmup` (R4: `kissat_warmup`)
- `kissat_walk` (R4: `kissat_walk`)
- `kissat_rephase` (R4: `kissat_rephase`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! walk "#include \"kissat_internal.h\"

extern u64 f64u_add(u64 a, u64 b);
extern u64 f64u_sub(u64 a, u64 b);
extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_div(u64 a, u64 b);
extern u64 f64u_from_u64(u64 x);
extern u64 f64u_to_u64(u64 a);
extern u64 kissat_nlogpown(u64 count, u64 exponent);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_assign(FullHdr *h, u32 lit, u32 rsn);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern u64 kissat_get_watermark(FullHdr *h, u64 kind);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern u64 kissat_propagate_beyond_conflicts(FullHdr *h);
extern void kissat_watch_large_clauses(FullHdr *h);
extern void kissat_flush_binary_watches(FullHdr *h);
extern u64 kissat_next_decision_variable(FullHdr *h);
extern void kissat_forward_flush_large(FullHdr *h);

void kissat_walk_enter_dense(FullHdr *h) {
  u64 cv = h->cur_vars;
  u64 nlits = cv << 1;
  if (nlits == 0ULL) { return; }
  kissat_forward_flush_large(h);
  if (h->wcap == 0ULL) { return; }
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
            if (lv == (i8)0 && vals[ot] == (i8)0 && l < (u64)ot) {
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

u64 kissat_walk_fit_cbval(FullHdr *h, u64 ncl, u64 tot_lits) {
  if (h->scratch_cap < 2208ULL || ncl == 0ULL) { return 0ULL; }
  u64 *tbl = (u64 *)h->scratch_buf;
  u64 widx = h->walk_cnt_stat + 1ULL;
  u64 cb = 0x4000000000000000ULL;
  if ((widx & 1ULL) != 0ULL) {
    u64 size = f64u_div(f64u_from_u64(tot_lits), f64u_from_u64(ncl));
    u64 x0 = 0x0000000000000000ULL; u64 x1 = 0x4008000000000000ULL;
    u64 y0 = 0x4000000000000000ULL; u64 y1 = 0x4004000000000000ULL;
    if (size <= 0x4008000000000000ULL) {
      x0 = 0x0000000000000000ULL; x1 = 0x4008000000000000ULL;
      y0 = 0x4000000000000000ULL; y1 = 0x4004000000000000ULL;
    } else if (size <= 0x4010000000000000ULL) {
      x0 = 0x4008000000000000ULL; x1 = 0x4010000000000000ULL;
      y0 = 0x4004000000000000ULL; y1 = 0x4006CCCCCCCCCCCDULL;
    } else if (size <= 0x4014000000000000ULL) {
      x0 = 0x4010000000000000ULL; x1 = 0x4014000000000000ULL;
      y0 = 0x4006CCCCCCCCCCCDULL; y1 = 0x400D99999999999AULL;
    } else if (size <= 0x4018000000000000ULL) {
      x0 = 0x4014000000000000ULL; x1 = 0x4018000000000000ULL;
      y0 = 0x400D99999999999AULL; y1 = 0x4014666666666666ULL;
    } else {
      x0 = 0x4018000000000000ULL; x1 = 0x401C000000000000ULL;
      y0 = 0x4014666666666666ULL; y1 = 0x401D99999999999AULL;
    }
    u64 dx = f64u_sub(x1, x0);
    u64 dy = f64u_sub(y1, y0);
    u64 num = f64u_mul(dy, f64u_sub(size, x0));
    cb = f64u_add(f64u_div(num, dx), y0);
  }
  u64 base = f64u_div(0x3FF0000000000000ULL, cb);
  u64 next = 0x3FF0000000000000ULL;
  u64 epsilon = next;
  u64 i = 0ULL;
  while (next != 0ULL && i < 1080ULL) {
    epsilon = next;
    tbl[i] = epsilon;
    i = i + 1ULL;
    next = f64u_mul(epsilon, base);
  }
  tbl[1080ULL] = i;
  tbl[1081ULL] = epsilon;
  // -- suspected bug: (upstream walk.c:470,743 C42/UPBUG-01) starts flipped at 1 so run steps
  // by 2 (odd indices only), matching upstream double flipped++ increment.
  tbl[1082ULL] = h->rng_state ^ widx; tbl[1083ULL] = 1ULL;
  return i;
}

u64 kissat_walk_effort(FullHdr *h, u64 max_flips) { (void)max_flips;
  u64 st = h->search_ticks;
  u64 mt = (h->probing != 0ULL) ? kissat_get_watermark(h, M6_WM_PROBE_TICKS)
                                : kissat_get_watermark(h, M6_WM_ELIM_TICKS);
  u64 dt = (st > mt) ? (st - mt) : 0ULL;
  if (dt < 10000000ULL) { dt = 10000000ULL; }
  return (dt * 50ULL) / 1000ULL;
}

void kissat_walk_init_values(FullHdr *h) {
  u64 cv = h->cur_vars;
  if (cv > h->max_vars) { cv = h->max_vars; }
  i8 *vals = (i8 *)h->values;
  i8 *wvals = (i8 *)h->walk_vals;
  i8 *wbest = (i8 *)h->walk_best;
  i8 *ph = (i8 *)h->phases;
  i8 *pt = (i8 *)h->phases_target;
  u32 *fl = (u32 *)h->flags;
  u32 *trc = (u32 *)h->tarjan_reach;
  u64 v = 0ULL;
  while (v < cv) {
    i8 rv = vals[v << 1];
    i8 p = (i8)1;
    if (rv != (i8)0) {
      p = rv;
    } else if ((fl[v] & FL_ACTIVE) != 0u) {
      p = ph[v];
      if (h->stable != 0ULL && pt[v] != (i8)0) {
        p = pt[v];
      }
      if (p == (i8)0) { p = (i8)1; }
    }
    wvals[v << 1] = p;
    wvals[(v << 1) | 1ULL] = (p < (i8)0) ? (i8)1 : (i8)(-1);
    wbest[v] = p;
    v = v + 1ULL;
  }
  u64 two_v = cv << 1;
  u64 l = 0ULL;
  while (l < two_v) {
    trc[l] = 0u;
    l = l + 1ULL;
  }
}

u64 kissat_walk_collect_clauses(FullHdr *h) {
  u64 cv = h->cur_vars;
  u64 scap = h->scratch_cap;
  if (cv == 0ULL || cv > h->max_vars || scap < 2300ULL) { return 0ULL; }
  u64 two_v = cv << 1;
  u64 wlen = h->wlen;
  u64 alen = h->arena_len;
  i8 *vals = (i8 *)h->values;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u32 *scr = (u32 *)h->scratch_buf;
  u64 ncl = 0ULL;
  u64 tot_lits = 0ULL;
  bool full = false;
  u64 lit0 = 0ULL;
  while (lit0 < two_v && !full) {
    if (vals[lit0] <= (i8)0) {
      u64 off = (u64)wvec[lit0 << 1];
      u64 sz = (u64)wvec[(lit0 << 1) + 1ULL];
      if (off <= wlen && sz <= wlen - off) {
        u64 end = off + sz;
        u64 k = off;
        while (k < end && !full) {
          u32 w0 = wstk[k];
          k = k + 1ULL;
          if ((w0 & PW_BIN_FLAG) != 0u) {
            u32 lit1 = w0 & PW_LIT_MASK;
            if ((u64)lit1 < two_v && lit0 < (u64)lit1 && vals[lit1] <= (i8)0 &&
                (vals[lit0] == (i8)0 || vals[lit1] == (i8)0)) {
              if (ncl + 1ULL > scap || tot_lits + 2ULL > scap ||
                  2200ULL + 5ULL * (ncl + 1ULL) + tot_lits + 2ULL > scap) {
                full = true;
              } else {
                scr[2200ULL + (ncl << 1)] = (u32)lit0 | PW_BIN_FLAG;
                scr[2200ULL + (ncl << 1) + 1ULL] = lit1;
                ncl = ncl + 1ULL;
                tot_lits = tot_lits + 2ULL;
              }
            }
          } else {
            if (k < end) { k = k + 1ULL; }
          }
        }
      }
    }
    lit0 = lit0 + 1ULL;
  }
  u64 cref = 0ULL;
  while (cref + 3ULL <= alen && !full) {
    u32 hdr = ar[cref];
    u32 csz = ar[cref + 2ULL];
    if ((hdr & (PH_GARB | PH_RED)) == 0u && csz >= 3u && (u64)csz <= alen &&
        cref + 3ULL + (u64)csz <= alen) {
      bool rsat = false;
      u64 un_cnt = 0ULL;
      u32 j = 0u;
      while (j < csz) {
        u32 lit = ar[cref + 3ULL + (u64)j];
        if ((u64)lit < two_v) {
          i8 rv = vals[lit];
          if (rv > (i8)0) {
            ar[cref] = hdr | PH_GARB;
            h->arena_garbage = h->arena_garbage + 3ULL + (u64)csz;
            if (h->num_irred > 0ULL) { h->num_irred = h->num_irred - 1ULL; }
            rsat = true; break;
          }
          if (rv == (i8)0) { un_cnt = un_cnt + 1ULL; }
        }
        j = j + 1u;
      }
      if (!rsat && un_cnt > 0ULL) {
        if (un_cnt > scap || ncl + 1ULL > scap || tot_lits + un_cnt > scap ||
            2200ULL + 5ULL * (ncl + 1ULL) + tot_lits + un_cnt > scap) {
          full = true;
        } else {
          scr[2200ULL + (ncl << 1)] = (u32)cref;
          scr[2200ULL + (ncl << 1) + 1ULL] = 0u;
          ncl = ncl + 1ULL;
          tot_lits = tot_lits + un_cnt;
        }
      }
    }
    u64 nc = (u64)kissat_arena_next(h, (u32)cref);
    if (nc <= cref) { break; }
    cref = nc;
  }
  if (full) { return 0ULL; }
  return ((ncl & 0xFFFFFFFFULL) << 32) | (tot_lits & 0xFFFFFFFFULL);
}

u64 kissat_walk_connect_occurrences(FullHdr *h, u64 ncl) {
  u64 cv = h->cur_vars;
  u64 scap = h->scratch_cap;
  u64 alen = h->arena_len;
  if (cv == 0ULL || cv > h->max_vars || ncl == 0ULL || ncl > scap ||
      2200ULL + 5ULL * ncl > scap) {
    return 0ULL;
  }
  u64 two_v = cv << 1;
  u64 sat_base = 2200ULL + (ncl << 1);
  u64 upos_base = sat_base + ncl;
  u64 unsat_base = upos_base + ncl;
  u64 occ_base = unsat_base + ncl;
  u64 occ_cap = scap - occ_base;
  i8 *vals = (i8 *)h->values;
  i8 *wvals = (i8 *)h->walk_vals;
  u32 *ar = (u32 *)h->arena;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *trc = (u32 *)h->tarjan_reach;
  u32 *ws = (u32 *)h->wsort;
  u64 ulen = 0ULL;
  u64 c = 0ULL;
  while (c < ncl) {
    u32 w0 = scr[2200ULL + (c << 1)];
    u32 w1 = scr[2200ULL + (c << 1) + 1ULL];
    u32 sc = 0u;
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 l0 = w0 & PW_LIT_MASK;
      u32 l1 = w1;
      if ((u64)l0 < two_v && vals[l0] == (i8)0) {
        trc[l0] = trc[l0] + 1u;
        if (wvals[l0] > (i8)0) { sc = sc + 1u; }
      }
      if ((u64)l1 < two_v && vals[l1] == (i8)0) {
        trc[l1] = trc[l1] + 1u;
        if (wvals[l1] > (i8)0) { sc = sc + 1u; }
      }
    } else if ((u64)w0 + 3ULL <= alen) {
      u32 csz = ar[(u64)w0 + 2ULL];
      if (csz >= 3u && (u64)w0 + 3ULL + (u64)csz <= alen) {
        u32 j = 0u;
        while (j < csz) {
          u32 lit = ar[(u64)w0 + 3ULL + (u64)j];
          if ((u64)lit < two_v && vals[lit] == (i8)0) {
            trc[lit] = trc[lit] + 1u;
            if (wvals[lit] > (i8)0) { sc = sc + 1u; }
          }
          j = j + 1u;
        }
      }
    }
    scr[sat_base + c] = sc;
    if (sc == 0u && ulen < ncl) {
      scr[upos_base + c] = (u32)ulen;
      scr[unsat_base + ulen] = (u32)c;
      ulen = ulen + 1ULL;
    } else {
      scr[upos_base + c] = 0xFFFFFFFFu;
    }
    c = c + 1ULL;
  }
  u64 off = 0ULL;
  u64 l = 0ULL;
  while (l < two_v) {
    u64 cnt = (u64)trc[l];
    if (off > occ_cap) { off = occ_cap; }
    if (cnt > occ_cap - off) {
      cnt = occ_cap - off;
      trc[l] = (u32)cnt;
    }
    tmk[l] = (u32)off;
    ws[l] = (u32)off;
    off = off + cnt;
    l = l + 1ULL;
  }
  c = 0ULL;
  while (c < ncl) {
    u32 w0 = scr[2200ULL + (c << 1)];
    u32 w1 = scr[2200ULL + (c << 1) + 1ULL];
    if ((w0 & PW_BIN_FLAG) != 0u) {
      u32 l0 = w0 & PW_LIT_MASK;
      u32 l1 = w1;
      if ((u64)l0 < two_v && vals[l0] == (i8)0) {
        u64 wp = (u64)ws[l0];
        u64 lim = (u64)tmk[l0] + (u64)trc[l0];
        if (wp < lim && occ_base + wp < scap) {
          scr[occ_base + wp] = (u32)c;
          ws[l0] = (u32)(wp + 1ULL);
        }
      }
      if ((u64)l1 < two_v && vals[l1] == (i8)0) {
        u64 wp = (u64)ws[l1];
        u64 lim = (u64)tmk[l1] + (u64)trc[l1];
        if (wp < lim && occ_base + wp < scap) {
          scr[occ_base + wp] = (u32)c;
          ws[l1] = (u32)(wp + 1ULL);
        }
      }
    } else if ((u64)w0 + 3ULL <= alen) {
      u32 csz = ar[(u64)w0 + 2ULL];
      if (csz >= 3u && (u64)w0 + 3ULL + (u64)csz <= alen) {
        u32 j = 0u;
        while (j < csz) {
          u32 lit = ar[(u64)w0 + 3ULL + (u64)j];
          if ((u64)lit < two_v && vals[lit] == (i8)0) {
            u64 wp = (u64)ws[lit];
            u64 lim = (u64)tmk[lit] + (u64)trc[lit];
            if (wp < lim && occ_base + wp < scap) {
              scr[occ_base + wp] = (u32)c;
              ws[lit] = (u32)(wp + 1ULL);
            }
          }
          j = j + 1u;
        }
      }
    }
    c = c + 1ULL;
  }
  return ulen;
}

u32 kissat_walk_break_value(FullHdr *h, u32 not_lit, u64 ncl) {
  u64 cv = h->cur_vars;
  u64 scap = h->scratch_cap;
  if (cv == 0ULL || cv > h->max_vars || (u64)not_lit >= (cv << 1) ||
      ncl > scap || 2200ULL + 5ULL * ncl > scap) {
    return 0u;
  }
  u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *trc = (u32 *)h->tarjan_reach;
  u32 *scr = (u32 *)h->scratch_buf;
  u64 sat_base = 2200ULL + (ncl << 1);
  u64 occ_base = 2200ULL + 5ULL * ncl;
  u64 off = (u64)tmk[not_lit];
  u64 len = (u64)trc[not_lit];
  if (off > scap - occ_base) { return 0u; }
  if (len > scap - occ_base - off) { len = scap - occ_base - off; }
  u64 k = 0ULL;
  u32 brk = 0u;
  while (k < len) {
    u32 c = scr[occ_base + off + k];
    if ((u64)c < ncl && scr[sat_base + (u64)c] == 1u) { brk = brk + 1u; }
    k = k + 1ULL;
  }
  return brk;
}

u64 kissat_walk_pick_literal(FullHdr *h, u32 cl_id, u64 ncl) {
  u64 cv = h->cur_vars;
  u64 mx = h->max_vars;
  u64 scap = h->scratch_cap;
  u64 alen = h->arena_len;
  if (cv == 0ULL || cv > mx || ncl == 0ULL || (u64)cl_id >= ncl ||
      ncl > scap || 2200ULL + 5ULL * ncl > scap) {
    return 0xFFFFFFFFULL;
  }
  u64 two_v = cv << 1;
  i8 *vals = (i8 *)h->values;
  u32 *ar = (u32 *)h->arena;
  u32 *scr = (u32 *)h->scratch_buf;
  u64 *tbl = (u64 *)h->scratch_buf;
  u64 exps = tbl[1080ULL];
  u64 eps = tbl[1081ULL];
  u32 *trc = (u32 *)h->tarjan_reach;
  u32 *wk1 = (u32 *)h->work_stk1;
  u64 *wk2 = (u64 *)h->work_stk2;
  u32 w0 = scr[2200ULL + ((u64)cl_id << 1)];
  u32 w1 = scr[2200ULL + ((u64)cl_id << 1) + 1ULL];
  if ((w0 & PW_BIN_FLAG) != 0u) {
    u32 l0 = w0 & PW_LIT_MASK;
    u32 l1 = w1;
    bool ok0 = ((u64)l0 < two_v && vals[l0] == (i8)0);
    bool ok1 = ((u64)l1 < two_v && vals[l1] == (i8)0);
    if (!ok0 && !ok1) { return 0xFFFFFFFFULL; }
    if (ok0 && !ok1) {
      u32 b_ign0 = kissat_walk_break_value(h, l0 ^ 1u, ncl);
      (void)b_ign0;
      u64 r__ = tbl[1082ULL] * 6364136223846793005ULL + 1442695040888963407ULL;
      tbl[1082ULL] = r__;
      u64 psteps = 1ULL + (u64)trc[l0 ^ 1u];
      if (psteps > 0xFFFFFFFFULL) { psteps = 0xFFFFFFFFULL; }
      return (psteps << 32) | (u64)l0;
    }
    if (!ok0 && ok1) {
      u32 b_ign1 = kissat_walk_break_value(h, l1 ^ 1u, ncl);
      (void)b_ign1;
      u64 r__ = tbl[1082ULL] * 6364136223846793005ULL + 1442695040888963407ULL;
      tbl[1082ULL] = r__;
      u64 psteps = 1ULL + (u64)trc[l1 ^ 1u];
      if (psteps > 0xFFFFFFFFULL) { psteps = 0xFFFFFFFFULL; }
      return (psteps << 32) | (u64)l1;
    }
    u32 b0 = kissat_walk_break_value(h, l0 ^ 1u, ncl);
    u32 b1 = kissat_walk_break_value(h, l1 ^ 1u, ncl);
    u64 s0 = ((u64)b0 < exps) ? tbl[b0] : eps;
    u64 s1 = ((u64)b1 < exps) ? tbl[b1] : eps;
    u64 sum = f64u_add(s0, s1);
    u64 r__ = tbl[1082ULL] * 6364136223846793005ULL + 1442695040888963407ULL;
    tbl[1082ULL] = r__;
    u64 r32__ = r__ >> 32;
    u64 rnd = (r32__ == 0ULL) ? 0ULL : (f64u_from_u64(r32__) - (32ULL << 52));
    u64 thr = f64u_mul(sum, rnd);
    u64 psteps = 2ULL + (u64)trc[l0 ^ 1u] + (u64)trc[l1 ^ 1u];
    if (psteps > 0xFFFFFFFFULL) { psteps = 0xFFFFFFFFULL; }
    u32 chosen = (thr < s0) ? l0 : l1;
    return (psteps << 32) | (u64)chosen;
  }
  if ((u64)w0 + 3ULL > alen) { return 0xFFFFFFFFULL; }
  u32 csz = ar[(u64)w0 + 2ULL];
  if (csz < 3u || (u64)w0 + 3ULL + (u64)csz > alen) { return 0xFFFFFFFFULL; }
  u64 sum = 0ULL;
  u64 stored = 0ULL;
  u64 cnt = 0ULL;
  u64 psteps = 0ULL;
  u32 tail_i = csz;
  u32 last_lit = 0xFFFFFFFFu;
  u32 j = 0u;
  while (j < csz) {
    u32 lit = ar[(u64)w0 + 3ULL + (u64)j];
    if ((u64)lit < two_v && vals[lit] == (i8)0) {
      u32 nlit = lit ^ 1u;
      u32 b = kissat_walk_break_value(h, nlit, ncl);
      u64 sc = ((u64)b < exps) ? tbl[b] : eps;
      sum = f64u_add(sum, sc);
      psteps = psteps + 1ULL + (u64)trc[nlit];
      last_lit = lit;
      cnt = cnt + 1ULL;
      if (stored < mx) {
        wk1[stored] = lit;
        wk2[stored] = sc;
        stored = stored + 1ULL;
      } else if (tail_i == csz) {
        tail_i = j;
      }
    }
    j = j + 1u;
  }
  if (cnt == 0ULL || last_lit == 0xFFFFFFFFu) { return 0xFFFFFFFFULL; }
  u64 r__ = tbl[1082ULL] * 6364136223846793005ULL + 1442695040888963407ULL;
  tbl[1082ULL] = r__;
  u64 r32__ = r__ >> 32;
  u64 rnd = (r32__ == 0ULL) ? 0ULL : (f64u_from_u64(r32__) - (32ULL << 52));
  u64 thr = f64u_mul(sum, rnd);
  u64 acc = 0ULL;
  u32 chosen = 0xFFFFFFFFu;
  u64 sidx = 0ULL;
  while (sidx < stored) {
    acc = f64u_add(acc, wk2[sidx]);
    if (thr < acc) { chosen = wk1[sidx]; break; }
    sidx = sidx + 1ULL;
  }
  if (chosen == 0xFFFFFFFFu && tail_i < csz) {
    u32 k = tail_i;
    while (k < csz) {
      u32 lit = ar[(u64)w0 + 3ULL + (u64)k];
      if ((u64)lit < two_v && vals[lit] == (i8)0) {
        u32 b = kissat_walk_break_value(h, lit ^ 1u, ncl);
        u64 sc = ((u64)b < exps) ? tbl[b] : eps;
        acc = f64u_add(acc, sc);
        if (thr < acc) { chosen = lit; break; }
      }
      k = k + 1u;
    }
  }
  if (chosen == 0xFFFFFFFFu) { chosen = last_lit; }
  if (psteps > 0xFFFFFFFFULL) { psteps = 0xFFFFFFFFULL; }
  return (psteps << 32) | (u64)chosen;
}

u64 kissat_walk_flip_literal(FullHdr *h, u32 flip_lit, u64 ncl, u64 ulen) {
  u64 cv = h->cur_vars;
  u64 scap = h->scratch_cap;
  if (cv == 0ULL || cv > h->max_vars || (u64)flip_lit >= (cv << 1) ||
      ncl == 0ULL || ncl > scap || 2200ULL + 5ULL * ncl > scap) {
    return (ulen > ncl) ? ncl : ulen;
  }
  i8 *wvals = (i8 *)h->walk_vals;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *trc = (u32 *)h->tarjan_reach;
  u32 not_lit = flip_lit ^ 1u;
  wvals[flip_lit] = (i8)1;
  wvals[not_lit] = (i8)(-1);
  u64 sat_base = 2200ULL + (ncl << 1);
  u64 upos_base = sat_base + ncl;
  u64 unsat_base = upos_base + ncl;
  u64 occ_base = unsat_base + ncl;
  u64 cur_u = (ulen > ncl) ? ncl : ulen;
  u64 swap_steps = 0ULL;
  u64 off_m = (u64)tmk[flip_lit];
  u64 len_m = (u64)trc[flip_lit];
  if (off_m <= scap - occ_base) {
    if (len_m > scap - occ_base - off_m) { len_m = scap - occ_base - off_m; }
    u64 k = 0ULL;
    while (k < len_m) {
      u32 c = scr[occ_base + off_m + k];
      if ((u64)c < ncl) {
        u32 sc = scr[sat_base + (u64)c];
        scr[sat_base + (u64)c] = sc + 1u;
        if (sc == 0u && cur_u > 0ULL && cur_u <= ncl) {
          u32 pos = scr[upos_base + (u64)c];
          if ((u64)pos < cur_u) {
            u32 last_c = scr[unsat_base + cur_u - 1ULL];
            if (last_c != c) { swap_steps = swap_steps + 1ULL; }
            scr[unsat_base + (u64)pos] = last_c;
            if ((u64)last_c < ncl) { scr[upos_base + (u64)last_c] = pos; }
            scr[upos_base + (u64)c] = 0xFFFFFFFFu;
            cur_u = cur_u - 1ULL;
          }
        }
      }
      k = k + 1ULL;
    }
  }
  u64 off_b = (u64)tmk[not_lit];
  u64 len_b = (u64)trc[not_lit];
  if (off_b <= scap - occ_base) {
    if (len_b > scap - occ_base - off_b) { len_b = scap - occ_base - off_b; }
    u64 k = 0ULL;
    while (k < len_b) {
      u32 c = scr[occ_base + off_b + k];
      if ((u64)c < ncl) {
        u32 sc = scr[sat_base + (u64)c];
        if (sc > 0u) {
          sc = sc - 1u;
          scr[sat_base + (u64)c] = sc;
          if (sc == 0u && cur_u < ncl) {
            scr[upos_base + (u64)c] = (u32)cur_u;
            scr[unsat_base + cur_u] = c;
            cur_u = cur_u + 1ULL;
          }
        }
      }
      k = k + 1ULL;
    }
  }
  u64 fsteps = 2ULL + (u64)trc[flip_lit] + (u64)trc[not_lit] + swap_steps;
  if (fsteps > 0xFFFFFFFFULL) { fsteps = 0xFFFFFFFFULL; }
  return (fsteps << 32) | (cur_u & 0xFFFFFFFFULL);
}

void kissat_walk_save_minimum(FullHdr *h, u64 best_pos, bool trail_ok) {
  u64 cv = h->cur_vars;
  u64 mx = h->max_vars;
  if (cv == 0ULL || cv > mx) { return; }
  u64 limit = (cv >> 2) + 1ULL;
  i8 *vals = (i8 *)h->values;
  i8 *wbest = (i8 *)h->walk_best;
  i8 *ph = (i8 *)h->phases;
  u32 *fl = (u32 *)h->flags;
  u32 *ws = (u32 *)h->wsort;
  if (trail_ok && best_pos > 0ULL) {
    u64 lim = (best_pos > limit) ? limit : best_pos;
    u64 k = 0ULL;
    while (k < lim) {
      u32 bv = ws[k];
      if ((u64)bv < cv) {
        wbest[bv] = (wbest[bv] < (i8)0) ? (i8)1 : (i8)(-1);
      }
      k = k + 1ULL;
    }
  }
  u64 v = 0ULL;
  while (v < cv) {
    if (vals[v << 1] == (i8)0 && (fl[v] & FL_ACTIVE) != 0u) {
      i8 bv = wbest[v];
      if (bv != (i8)0) { ph[v] = bv; }
    }
    v = v + 1ULL;
  }
}

void kissat_walk_run(FullHdr *h) {
  u64 cv = h->cur_vars;
  u64 mx = h->max_vars;
  u64 scap = h->scratch_cap;
  if (cv == 0ULL || cv > mx || h->fuel == 0ULL || scap < 2300ULL) { return; }
  kissat_walk_enter_dense(h);
  if (h->oom != 0ULL) { return; }
  kissat_walk_init_values(h);
  u64 init_clauses = h->num_binary + h->num_irred;
  u64 col = kissat_walk_collect_clauses(h);
  u64 ncl = col >> 32;
  u64 tot_lits = col & 0xFFFFFFFFULL;
  u64 cl_div = (init_clauses > 0ULL) ? init_clauses : ncl;
  if (ncl == 0ULL || ncl > scap || 2200ULL + 5ULL * ncl > scap ||
      kissat_walk_fit_cbval(h, cl_div, tot_lits) == 0ULL) {
    kissat_watch_large_clauses(h);
    if (h->oom == 0ULL) {
      h->propagated = 0ULL;
      if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; }
    }
    h->walk_cnt_stat = h->walk_cnt_stat + 1ULL;
    return;
  }
  u64 ulen = kissat_walk_connect_occurrences(h, ncl);
  u64 init_u = ulen;
  u64 step_limit = kissat_walk_effort(h, 0ULL);
  u64 limit = (cv >> 2) + 1ULL;
  u64 two_v = cv << 1;
  u64 unsat_base = 2200ULL + 4ULL * ncl;
  i8 *wvals = (i8 *)h->walk_vals;
  i8 *wbest = (i8 *)h->walk_best;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *ws = (u32 *)h->wsort;
  u64 tlen = 0ULL;
  u64 best_pos = 0ULL;
  u64 best_u = ulen;
  bool trail_ok = true;
  u64 flips = 0ULL;
  u64 walk_steps = 0ULL;
  while (ulen > 0ULL && ulen <= ncl &&
         walk_steps < step_limit && h->fuel > 0ULL) {
    h->fuel = h->fuel - 1ULL;
    flips = flips + 1ULL;
    u64 *tbl__ = (u64 *)h->scratch_buf;
      // -- suspected bug: (upstream walk.c:470,743 C42/UPBUG-01) steps flipped by +2 so pick
      // indexes odd slots only, skipping 50% of even-length unsat queues (FID-5c parity).
    u64 upos = tbl__[1083ULL] % ulen;
    tbl__[1083ULL] = tbl__[1083ULL] + 2ULL;
    u32 cl_id = scr[unsat_base + upos];
    if ((u64)cl_id >= ncl) { break; }
    u64 pk = kissat_walk_pick_literal(h, cl_id, ncl);
    u32 flip_lit = (u32)(pk & 0xFFFFFFFFULL);
    walk_steps = walk_steps + (pk >> 32);
    if ((u64)flip_lit >= two_v) { continue; }
    u64 fl_ret = kissat_walk_flip_literal(h, flip_lit, ncl, ulen);
    ulen = fl_ret & 0xFFFFFFFFULL;
    walk_steps = walk_steps + (fl_ret >> 32);
    u32 fv = flip_lit >> 1;
    if (trail_ok) {
      if (tlen >= limit) {
        if (best_pos > 0ULL && best_pos <= tlen && tlen <= limit) {
          u64 k = 0ULL;
          while (k < best_pos) {
            u32 bv = ws[k];
            if ((u64)bv < cv) { wbest[bv] = (wbest[bv] < (i8)0) ? (i8)1 : (i8)(-1); }
            k = k + 1ULL;
          }
          u64 nlen = tlen - best_pos;
          k = 0ULL;
          while (k < nlen) { ws[k] = ws[best_pos + k]; k = k + 1ULL; }
          tlen = nlen;
          best_pos = 0ULL;
        } else {
          trail_ok = false;
          tlen = 0ULL;
          best_pos = 0ULL;
        }
      }
      if (trail_ok && tlen < limit) {
        ws[tlen] = fv;
        tlen = tlen + 1ULL;
      }
    }
    if (ulen < best_u) {
      best_u = ulen;
      if (trail_ok) {
        best_pos = tlen;
      } else {
        u64 k = 0ULL;
        while (k < cv) { wbest[k] = wvals[k << 1]; k = k + 1ULL; }
        best_pos = 0ULL;
        tlen = 0ULL;
        trail_ok = true;
      }
    }
  }
  if (best_u < init_u) {
    kissat_walk_save_minimum(h, best_pos, trail_ok);
  }
  kissat_watch_large_clauses(h);
  if (h->oom == 0ULL) {
    h->propagated = 0ULL;
    if (kissat_search_propagate(h) == 1ULL) { h->inconsistent = 1ULL; }
  }
  h->walk_cnt_stat = h->walk_cnt_stat + 1ULL;
}

void kissat_warmup(FullHdr *h) {
  if (h->cur_level != 0ULL || h->dense_mode != 0ULL || h->inconsistent != 0ULL ||
      h->unassigned == 0ULL || h->oom != 0ULL || h->fuel == 0ULL) {
    return;
  }
  u64 cv = h->cur_vars;
  u64 mx = h->max_vars;
  if (cv == 0ULL || cv > mx) { return; }
  u64 saved_ticks = h->search_ticks;
  u64 saved_prob = h->probing;
  i8 *ph = (i8 *)h->phases;
  i8 *pt = (i8 *)h->phases_target;
  u32 *ftrl = (u32 *)h->frame_trail;
  u32 *fdec = (u32 *)h->frame_dec;
  u64 steps = 0ULL;
  while (steps < cv && h->unassigned > 0ULL && h->oom == 0ULL && h->fuel > 0ULL) {
    u64 chosen = kissat_next_decision_variable(h);
    if (chosen == 0xFFFFFFFFFFFFFFFFULL) { break; }
    i8 dph = ph[chosen];
    if (h->stable != 0ULL && pt[chosen] != (i8)0) { dph = pt[chosen]; }
    u32 lit = (dph < (i8)0) ? ((u32)(chosen << 1) | 1u) : (u32)(chosen << 1);
    u64 nlvl = h->cur_level + 1ULL;
    if (nlvl > mx) { break; }
    ftrl[nlvl] = (u32)h->trail_end;
    fdec[nlvl] = lit;
    h->cur_level = nlvl;
    kissat_assign(h, lit, 0xFFFFFFFFu);
    while (h->propagated < h->trail_end && h->oom == 0ULL && h->fuel > 0ULL) {
      u64 pr = kissat_propagate_beyond_conflicts(h);
      if (pr == 2ULL) { break; }
    }
    steps = steps + 1ULL;
  }
  h->probing = 1ULL;
  kissat_backtrack(h, 0ULL);
  h->probing = saved_prob;
  h->search_ticks = saved_ticks;
}

void kissat_walk(FullHdr *h) {
  kissat_warmup(h);
  kissat_walk_run(h);
}

void kissat_rephase(FullHdr *h) {
  if (h->stable == 0ULL) {
    h->rephase_limit = h->mode_confl_lim;
    return;
  }
  if (h->cur_level > 0ULL) {
    kissat_backtrack(h, 0ULL);
  }
  u64 fr = kissat_flush_trail(h);
  h->rephased = h->rephased + 1ULL;
  u64 step = (h->rephased - 1ULL) % 6ULL;
  i8 *ph = (i8 *)h->phases;
  i8 *pb = (i8 *)h->phases_best;
  u64 cv = h->cur_vars;
  if (step == 0ULL || step == 3ULL) {
    u64 v = 0ULL;
    while (v < cv) {
      if (pb[v] != (i8)0) {
        ph[v] = pb[v];
      }
      v = v + 1ULL;
    }
    h->best_assigned = 0ULL;
  } else if (step == 1ULL || step == 4ULL) {
    kissat_walk(h);
  } else if (step == 2ULL) {
    u64 v = 0ULL;
    while (v < cv) {
      ph[v] = (i8)255;
      v = v + 1ULL;
    }
  } else {
    u64 v = 0ULL;
    while (v < cv) {
      ph[v] = (i8)1;
      v = v + 1ULL;
    }
  }
  i8 *pt = (i8 *)h->phases_target;
  u64 k = 0ULL;
  while (k < cv) {
    pt[k] = ph[k];
    k = k + 1ULL;
  }
  h->target_assigned = 0ULL;
  u64 cnt = h->rephased;
  u64 scaled = f64u_to_u64(f64u_mul(0x408F400000000000ULL, kissat_nlogpown(cnt, 3ULL)));
  h->rephase_limit = h->conflicts + scaled;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Walk
