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
# Kissat C0 Embedded Kitten Sub-Solver (K6) (`Src/Kitten.lean`)

Mirrors upstream `kissat/src/kitten.c` (`14` live functions, DAG level `L0`):
- `kitten_max_vars` (R4: `kitten_max_vars`)
- `kitten_add_ticks` (R4: `kitten_add_ticks`)
- `kitten_init` (R4: `kitten_init`)
- `kitten_watch_clause` (R4: `kitten_watch_clause`)
- `kitten_assign` (R4: `kitten_assign`)
- `kitten_add_clause` (R4: `kitten_add_clause`)
- `kitten_move_to_front` (R4: `kitten_move_to_front`)
- `kitten_backtrack` (R4: `kitten_backtrack`)
- `kitten_propagate` (R4: `kitten_propagate`)
- `kitten_analyze_clause` (R4: `kitten_analyze_clause`)
- `kitten_analyze` (R4: `kitten_analyze`)
- `kitten_solve` (R4: `kitten_solve`)
- `kitten_flip_literal` (R4: `kitten_flip_literal`)
- `kitten_add_live_clause` (R4: `kitten_add_live_clause`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! kitten "
#include \"kissat_internal.h\"

u64 kitten_max_vars(u64 cap) {
  if (cap < K6_MIN_SCR) { return 0ULL; }
  if (cap >= 524288ULL) { return K6_MAX_V; }
  u64 raw = ((cap - 1312ULL) / 45ULL) & 0xFFFFFFFFFFFFFFC0ULL;
  if (raw < 512ULL) { return 512ULL; }
  if (raw > K6_MAX_V) { return K6_MAX_V; }
  return raw;
}

void kitten_add_ticks(u32 *k, u64 delta) {
  u64 cur = (u64)k[K6H_TICKS];
  u64 rem = 0xFFFFFFFFULL - cur;
  k[K6H_TICKS] = (delta >= rem) ? 0xFFFFFFFFu : (u32)(cur + delta);
}

void kitten_init(FullHdr *h, u32 nv) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u || nv > mv_cap) { return; }
  u32 mv = 256u;
  while (mv < nv && mv < mv_cap) { mv = mv << 1; }
  if (mv > mv_cap) { mv = mv_cap; }
  u32 mc = mv << 3;
  u32 max_mc = mv_cap << 2;
  if (mc > max_mc) { mc = max_mc; }
  u32 *gu_hw = (u32 *)h->glue_used;
  u32 hw = gu_hw[33];
  u32 base = 1280u + (mv_cap << 1);
  u32 *k = ((u32 *)h->scratch_buf) + base;
  u32 prev_mv = k[K6H_MAX_V];
  u32 lim = nv;
  if (nv == mv && prev_mv == mv && hw < mv) { lim = hw; }
  u32 i = 0u;
  while (i < 32u) { k[i] = 0u; i = i + 1u; }
  k[K6H_NV] = nv; k[K6H_UNASS] = nv;
  k[K6H_TICK_LIM] = 16384u;
  k[K6H_MAX_V] = mv; k[K6H_MAX_ORIG] = mv_cap * 3u; k[K6H_MAX_CL] = mc;
  k[K6H_ACAP] = (u32)(h->scratch_cap - (u64)(base + 32u + 12u * mv + (mv >> 1) + 6u * mc));
  if (nv == 0u) {
    k[K6H_QFIRST] = 0xFFFFFFFFu; k[K6H_QLAST] = 0xFFFFFFFFu; k[K6H_QSEARCH] = 0xFFFFFFFFu;
  } else {
    k[K6H_QFIRST] = 0u; k[K6H_QLAST] = nv - 1u; k[K6H_QSEARCH] = nv - 1u; k[K6H_QSTAMP] = nv;
  }
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv);
  u32 *qprev = k + (32u + 2u * mv); u32 *qnext = k + (32u + 3u * mv);
  u32 *qst = k + (32u + 4u * mv); u32 *flags = k + (32u + 6u * mv);
  if (lim > 0u) {
    i = 0u;
    while (i < lim) { lvl[i] = 0u; i = i + 1u; }
    i = 0u;
    while (i < lim) { rsn[i] = 0xFFFFFFFFu; i = i + 1u; }
    i = 0u;
    while (i < lim) { flags[i] = 0u; i = i + 1u; }
    i = 0u;
    while (i < lim) { qst[i] = i + 1u; i = i + 1u; }
    qprev[0] = 0xFFFFFFFFu;
    i = 1u;
    while (i < lim) { qprev[i] = i - 1u; i = i + 1u; }
    i = 0u;
    while (i < lim) { qnext[i] = i + 1u; i = i + 1u; }
    if (nv > 0u && nv - 1u < lim) { qnext[nv - 1u] = 0xFFFFFFFFu; }
  }
  u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 nl = lim << 1;
  i = 0u;
  while (i < nl) { vals[i] = (u8)0; i = i + 1u; }
  i = 0u;
  while (i < nl) { whead[i] = 0xFFFFFFFFu; i = i + 1u; }
  if (nv == mv) { gu_hw[33] = 0u; }
  else if (prev_mv != mv) { gu_hw[33] = 0xFFFFFFFFu; }
  else if (hw < nv) { gu_hw[33] = nv; }
}

void kitten_watch_clause(u32 *k, u32 cid, u32 l0, u32 l1) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *wlink = whead + (mv << 1);
  u32 *cl_sz = wlink + (mc << 2) + mc;
  u32 bf = (cl_sz[cid] == 2u) ? K6_BIN_FLAG : 0u;
  u32 w0 = cid << 1; u32 w1 = w0 | 1u;
  u32 w0p = w0 << 1; u32 w1p = w1 << 1;
  wlink[w0p] = whead[l0]; wlink[w0p + 1u] = l1 | bf; whead[l0] = w0;
  wlink[w1p] = whead[l1]; wlink[w1p + 1u] = l0 | bf; whead[l1] = w1;
}

void kitten_assign(u32 *k, u32 lit, u32 rsn_cid) {
  u32 mv = k[K6H_MAX_V]; u32 v = lit >> 1; u32 te = k[K6H_TRL_END];
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv); u32 *trl = k + (32u + 5u * mv);
  u32 *flags = k + (32u + 6u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  vals[lit] = (u8)1; vals[lit ^ 1u] = (u8)2;
  lvl[v] = k[K6H_LVL]; rsn[v] = rsn_cid;
  trl[te] = lit; k[K6H_TRL_END] = te + 1u;
  if (k[K6H_UNASS] > 0u) { k[K6H_UNASS] = k[K6H_UNASS] - 1u; }
  u32 fl = flags[v];
  flags[v] = ((lit & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
}

bool kitten_add_clause(FullHdr *h, u32 *lits, u32 sz) {
  u32 *gu_hw = (u32 *)h->glue_used;
  u32 hw = gu_hw[33];
  if (hw != 0xFFFFFFFFu) {
    u32 xi = 0u;
    while (xi < sz) {
      u32 xv = (lits[xi] >> 1) + 1u;
      if (xv > hw) { hw = xv; }
      xi = xi + 1u;
    }
    gu_hw[33] = hw;
  }
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return false; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  if (sz == 0u) { k[K6H_INCONS] = 1u; return true; }
  if (sz == 1u) {
    u8 *vals = (u8 *)(k + (32u + 10u * mv));
    u32 ul = lits[0]; u8 uv = vals[ul];
    if (uv == (u8)2) { k[K6H_INCONS] = 1u; }
    else if (uv == (u8)0) { kitten_assign(k, ul, 0xFFFFFFFFu); }
    return true;
  }
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN];
  if (nc >= mc || off + sz > k[K6H_ACAP]) { return false; }
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc;
  u32 *arena = cl_sz + mc;
  u32 i = 0u;
  while (i < sz) { arena[off + i] = lits[i]; i = i + 1u; }
  k[K6H_ALEN] = off + sz;
  cl_off[nc] = off; cl_sz[nc] = sz;
  k[K6H_NC] = nc + 1u;
  kitten_add_ticks(k, 1ULL);
  kitten_watch_clause(k, nc, lits[0], lits[1]);
  return true;
}

void kitten_move_to_front(u32 *k, u32 v) {
  u32 nv = k[K6H_NV];
  if (v >= nv || v == k[K6H_QLAST]) { return; }
  u32 mv = k[K6H_MAX_V];
  u32 *qprev = k + (32u + 2u * mv); u32 *qnext = k + (32u + 3u * mv);
  u32 *qst = k + (32u + 4u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 pv = qprev[v]; u32 nxt = qnext[v];
  if (vals[v << 1] != (u8)0 && v == k[K6H_QSEARCH]) {
    if (pv < nv) { k[K6H_QSEARCH] = pv; } else if (nxt < nv) { k[K6H_QSEARCH] = nxt; }
  }
  if (pv >= nv) { k[K6H_QFIRST] = nxt; } else { qnext[pv] = nxt; }
  if (nxt >= nv) { k[K6H_QLAST] = pv; } else { qprev[nxt] = pv; }
  u32 ol = k[K6H_QLAST];
  qprev[v] = ol; qnext[v] = 0xFFFFFFFFu; k[K6H_QLAST] = v;
  if (ol >= nv) { k[K6H_QFIRST] = v; } else { qnext[ol] = v; }
  if (k[K6H_QSTAMP] < 0xFFFFFFF0u) {
    k[K6H_QSTAMP] = k[K6H_QSTAMP] + 1u; qst[v] = k[K6H_QSTAMP];
  }
  if (vals[v << 1] == (u8)0) { k[K6H_QSEARCH] = v; }
}

void kitten_backtrack(u32 *k, u32 target_lvl) {
  u32 te = k[K6H_TRL_END];
  if (te == 0u) {
    if (k[K6H_PROP] > 0u) { k[K6H_PROP] = 0u; }
    k[K6H_LVL] = target_lvl;
    return;
  }
  u32 mv = k[K6H_MAX_V];
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv);
  u32 *qst = k + (32u + 4u * mv); u32 *trl = k + (32u + 5u * mv);
  u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 best_v = k[K6H_QSEARCH];
  u32 best_st = (best_v < k[K6H_NV]) ? qst[best_v] : 0u;
  u32 unass = k[K6H_UNASS];
  while (te > 0u) {
    u32 lit = trl[te - 1u]; u32 v = lit >> 1;
    if (lvl[v] <= target_lvl) { break; }
    te = te - 1u;
    vals[lit] = (u8)0; vals[lit ^ 1u] = (u8)0;
    lvl[v] = 0u; rsn[v] = 0xFFFFFFFFu;
    unass = unass + 1u;
    u32 st = qst[v];
    if (st > best_st) { best_st = st; best_v = v; }
  }
  k[K6H_UNASS] = unass;
  k[K6H_QSEARCH] = best_v;
  k[K6H_TRL_END] = te;
  if (k[K6H_PROP] > te) { k[K6H_PROP] = te; }
  k[K6H_LVL] = target_lvl;
}

u32 kitten_propagate(u32 *k) {
  u32 prop = k[K6H_PROP];
  u32 te = k[K6H_TRL_END];
  if (prop >= te) { return 0xFFFFFFFFu; }
  u32 mv = k[K6H_MAX_V];
  u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u;
  u32 *rsn = lvl + mv;
  u32 *trl = lvl + 5u * mv;
  u32 *flags = trl + mv;
  u32 *vals_w = flags + (mv << 2);
  u8 *vals = (u8 *)vals_w;
  u32 *whead = vals_w + (mv >> 1);
  u32 *wlink = whead + (mv << 1);
  u32 *cl_off = wlink + (mc << 2);
  u32 *cl_sz = cl_off + mc;
  u32 *arena = cl_sz + mc;
  u32 klvl = k[K6H_LVL];
  u32 unass = k[K6H_UNASS];
  u64 ticks = 0ULL;
  while (prop < te) {
    u32 lit = trl[prop];
    prop = prop + 1u;
    u32 nl = lit ^ 1u;
    u64 visits = 0ULL;
    u32 prev = 0xFFFFFFFFu;
    u32 w = whead[nl];
    while (w != 0xFFFFFFFFu) {
      u32 wp = w << 1;
      u32 nxt = wlink[wp];
      u32 wb = wlink[wp + 1u];
      visits = visits + 1ULL;
      u32 bv = wb & K6_LIT_MASK;
      u8 bvv = vals[bv];
      if (bvv == (u8)1) { prev = w; w = nxt; continue; }
      u32 cid = w >> 1;
      if ((wb & K6_BIN_FLAG) != 0u) {
        if (bvv == (u8)2) {
          k[K6H_PROP] = prop;
          k[K6H_TRL_END] = te;
          k[K6H_UNASS] = unass;
          u64 cur_t = (u64)k[K6H_TICKS];
          u64 dt = ticks + (visits >> 4) + 1ULL;
          u64 rem = 0xFFFFFFFFULL - cur_t;
          k[K6H_TICKS] = (dt >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + dt);
          return cid;
        }
        if (bvv == (u8)0) {
          u32 v = bv >> 1;
          vals[bv] = (u8)1; vals[bv ^ 1u] = (u8)2;
          lvl[v] = klvl; rsn[v] = cid;
          trl[te] = bv; te = te + 1u;
          if (unass > 0u) { unass = unass - 1u; }
          u32 fl = flags[v];
          flags[v] = ((bv & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
        }
        prev = w; w = nxt; continue;
      }
      u32 slot = w & 1u;
      u32 off = cl_off[cid];
      u32 sz = cl_sz[cid];
      u32 *cl = arena + off;
      u32 other = cl[slot ^ 1u];
      ticks = ticks + 1ULL;
      u8 ov = vals[other];
      if (ov == (u8)1) { wlink[wp + 1u] = other; prev = w; w = nxt; continue; }
      u32 r = 2u; u32 ri = 0xFFFFFFFFu; u32 repl = 0u;
      while (r < sz) {
        u32 cand = cl[r];
        if (vals[cand] != (u8)2) { ri = r; repl = cand; break; }
        r = r + 1u;
      }
      if (ri != 0xFFFFFFFFu) {
        cl[slot] = repl; cl[ri] = nl;
        if (prev == 0xFFFFFFFFu) { whead[nl] = nxt; } else { wlink[prev << 1] = nxt; }
        wlink[wp] = whead[repl]; wlink[wp + 1u] = other; whead[repl] = w;
        w = nxt; continue;
      }
      wlink[wp + 1u] = other; prev = w; w = nxt;
      if (ov == (u8)2) {
        k[K6H_PROP] = prop;
        k[K6H_TRL_END] = te;
        k[K6H_UNASS] = unass;
        u64 cur_t = (u64)k[K6H_TICKS];
        u64 dt = ticks + (visits >> 4) + 1ULL;
        u64 rem = 0xFFFFFFFFULL - cur_t;
        k[K6H_TICKS] = (dt >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + dt);
        return cid;
      }
      if (ov == (u8)0) {
        u32 v = other >> 1;
        vals[other] = (u8)1; vals[other ^ 1u] = (u8)2;
        lvl[v] = klvl; rsn[v] = cid;
        trl[te] = other; te = te + 1u;
        if (unass > 0u) { unass = unass - 1u; }
        u32 fl = flags[v];
        flags[v] = ((other & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
      }
    }
    ticks = ticks + (visits >> 4) + 1ULL;
  }
  k[K6H_PROP] = prop;
  k[K6H_TRL_END] = te;
  k[K6H_UNASS] = unass;
  u64 cur_t = (u64)k[K6H_TICKS];
  u64 rem = 0xFFFFFFFFULL - cur_t;
  k[K6H_TICKS] = (ticks >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + ticks);
  return 0xFFFFFFFFu;
}

void kitten_analyze_clause(u32 *k, u32 cid, u32 skip_v) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *flags = k + (32u + 6u * mv);
  u32 *ana = k + (32u + 7u * mv); u32 *kl = k + (32u + 8u * mv);
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc;
  u32 clvl = k[K6H_LVL]; u32 off = cl_off[cid]; u32 sz = cl_sz[cid];
  u32 nana = k[K6H_NANA]; u32 nkl = k[K6H_NKL]; u32 opn = k[K6H_OPEN];
  u32 i = 0u;
  while (i < sz) {
    u32 l = arena[off + i]; u32 v = l >> 1;
    if (v != skip_v) {
      u32 vlvl = lvl[v];
      if (vlvl > 0u && (flags[v] & 2u) == 0u) {
        flags[v] = flags[v] | 2u;
        if (nana < mv) { ana[nana] = v; nana = nana + 1u; }
        if (vlvl == clvl) { opn = opn + 1u; }
        else if (nkl < mv) { kl[nkl] = l; nkl = nkl + 1u; }
      }
    }
    i = i + 1u;
  }
  k[K6H_NANA] = nana; k[K6H_NKL] = nkl; k[K6H_OPEN] = opn;
}

bool kitten_analyze(u32 *k, u32 confl_cid) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *rsn_arr = k + (32u + mv); u32 *trl = k + (32u + 5u * mv);
  u32 *flags = k + (32u + 6u * mv); u32 *ana = k + (32u + 7u * mv);
  u32 *kl = k + (32u + 8u * mv);
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc;
  k[K6H_NKL] = 1u; k[K6H_NANA] = 0u; k[K6H_OPEN] = 0u;
  kitten_analyze_clause(k, confl_cid, 0xFFFFFFFFu);
  u32 clvl = k[K6H_LVL]; u32 idx = k[K6H_TRL_END]; u32 uip = 0xFFFFFFFFu;
  while (k[K6H_OPEN] > 0u) {
    if (idx == 0u) { break; }
    idx = idx - 1u;
    u32 p = trl[idx]; u32 pv = p >> 1;
    if ((flags[pv] & 2u) != 0u && lvl[pv] == clvl) {
      k[K6H_OPEN] = k[K6H_OPEN] - 1u;
      if (k[K6H_OPEN] == 0u) { uip = p ^ 1u; break; }
      u32 rsn = rsn_arr[pv];
      if (rsn == 0xFFFFFFFFu) { uip = p ^ 1u; break; }
      kitten_analyze_clause(k, rsn, pv);
    }
  }
  u32 nana = k[K6H_NANA];
  u32 ai = 0u;
  while (ai < nana) {
    u32 av = ana[ai]; flags[av] = flags[av] & (~2u); ai = ai + 1u;
  }
  if (uip == 0xFFFFFFFFu) { return false; }
  kl[0] = uip;
  u32 nkl = k[K6H_NKL]; u32 jlvl = 0u; u32 wi = 1u; u32 i = 1u;
  while (i < nkl) {
    u32 il = lvl[kl[i] >> 1];
    if (il > jlvl) { jlvl = il; wi = i; }
    i = i + 1u;
  }
  if (nkl >= 2u && wi != 1u) { u32 t = kl[1]; kl[1] = kl[wi]; kl[wi] = t; }
  kitten_backtrack(k, jlvl);
  ai = 0u; while (ai < nana) { kitten_move_to_front(k, ana[ai]); ai = ai + 1u; }
  if (nkl == 1u) { kitten_assign(k, uip, 0xFFFFFFFFu); return true; }
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN]; u32 cap = k[K6H_ACAP];
  if (nc >= mc || off + nkl > cap) { return false; }
  i = 0u; while (i < nkl) { arena[off + i] = kl[i]; i = i + 1u; }
  k[K6H_ALEN] = off + nkl;
  cl_off[nc] = off; cl_sz[nc] = nkl; k[K6H_NC] = nc + 1u;
  kitten_watch_clause(k, nc, kl[0], kl[1]);
  kitten_assign(k, uip, nc);
  return true;
}

u64 kitten_solve(FullHdr *h, u64 tick_lim) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return 0ULL; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V];
  if (k[K6H_LVL] != 0u) { kitten_backtrack(k, 0u); }
  if (k[K6H_INCONS] != 0u) { k[K6H_STATUS] = 20u; return 20ULL; }
  u64 cur_t = (u64)k[K6H_TICKS];
  u64 rem_t = 0xFFFFFFFFULL - cur_t;
  u32 tlim = (tick_lim >= rem_t) ? 0xFFFFFFFFu : (u32)(cur_t + tick_lim);
  k[K6H_TICK_LIM] = tlim;
  k[K6H_STATUS] = 0u;
  u32 confl = kitten_propagate(k);
  if (confl != 0xFFFFFFFFu) { k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return 20ULL; }
  u32 *qprev = k + (32u + 2u * mv); u32 *flags = k + (32u + 6u * mv);
  u32 *assump = k + (32u + 9u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 nv = k[K6H_NV]; u32 na = k[K6H_NASSUMP]; u32 phase = k[K6H_PHASE];
  u64 fuel = h->fuel;
  while (k[K6H_TICKS] < tlim && fuel > 0ULL) {
    fuel = fuel - 1ULL;
    if (confl != 0xFFFFFFFFu) {
      if (k[K6H_LVL] == 0u) {
        h->fuel = fuel; k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return 20ULL;
      }
      if (!kitten_analyze(k, confl)) { h->fuel = fuel; k[K6H_STATUS] = 0u; return 0ULL; }
      confl = kitten_propagate(k);
      continue;
    }
    if (na > 0u) {
      u32 ad = 0u; bool did_assump = false;
      while (ad < na) {
        u32 a = assump[ad]; u8 av = vals[a];
        if (av == (u8)2) { h->fuel = fuel; k[K6H_STATUS] = 20u; return 20ULL; }
        if (av == (u8)0) {
          k[K6H_LVL] = k[K6H_LVL] + 1u; kitten_assign(k, a, 0xFFFFFFFFu);
          confl = kitten_propagate(k); did_assump = true; break;
        }
        ad = ad + 1u;
      }
      if (did_assump) { continue; }
    }
    if (k[K6H_UNASS] == 0u) { h->fuel = fuel; k[K6H_STATUS] = 10u; return 10ULL; }
    u32 cur = k[K6H_QSEARCH]; u32 pick = 0xFFFFFFFFu; u32 steps = 0u;
    while (cur < nv && steps < nv) {
      if (vals[cur << 1] == (u8)0) { pick = cur; break; }
      cur = qprev[cur]; steps = steps + 1u;
    }
    if (pick == 0xFFFFFFFFu) {
      cur = k[K6H_QLAST]; steps = 0u;
      while (cur < nv && steps < nv) {
        if (vals[cur << 1] == (u8)0) { pick = cur; break; }
        cur = qprev[cur]; steps = steps + 1u;
      }
    }
    if (pick == 0xFFFFFFFFu) {
      cur = 0u;
      while (cur < nv) { if (vals[cur << 1] == (u8)0) { pick = cur; break; } cur = cur + 1u; }
    }
    if (pick == 0xFFFFFFFFu) { h->fuel = fuel; k[K6H_STATUS] = 10u; return 10ULL; }
    k[K6H_QSEARCH] = pick;
    u32 ph = (flags[pick] ^ phase) & 1u;
    k[K6H_LVL] = k[K6H_LVL] + 1u;
    kitten_assign(k, (pick << 1) | ph, 0xFFFFFFFFu);
    confl = kitten_propagate(k);
  }
  h->fuel = fuel;
  k[K6H_STATUS] = 0u;
  return 0ULL;
}

bool kitten_flip_literal(FullHdr *h, u32 lit) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return false; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 v = lit >> 1;
  u32 *lvl = k + 32u; u8 *vals = (u8 *)(k + (32u + 10u * mv));
  if (k[K6H_STATUS] != 10u || v >= k[K6H_NV] || vals[lit] != (u8)1 || lvl[v] == 0u) {
    return false;
  }
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *wlink = whead + (mv << 1);
  u32 *cl_off = wlink + (mc << 2);
  u32 *cl_sz = cl_off + mc;
  u32 *arena = cl_sz + mc;
  u32 w = whead[lit]; u32 prev = 0xFFFFFFFFu;
  u64 visits = 0ULL; u64 ticks = 1ULL; bool ok = true;
  while (w != 0xFFFFFFFFu) {
    u32 wp = w << 1;
    u32 nxt = wlink[wp]; u32 wb = wlink[wp + 1u];
    visits = visits + 1ULL;
    u32 bv = wb & K6_LIT_MASK;
    if ((wb & K6_BIN_FLAG) != 0u) {
      if (bv == lit || vals[bv] != (u8)1) { ok = false; break; }
      prev = w; w = nxt; continue;
    }
    if (bv != lit && vals[bv] == (u8)1) { prev = w; w = nxt; continue; }
    ticks = ticks + 1ULL;
    u32 cid = w >> 1; u32 slot = w & 1u; u32 off = cl_off[cid]; u32 sz = cl_sz[cid];
    u32 other = arena[off + (slot ^ 1u)];
    if (other != lit && vals[other] == (u8)1) {
      wlink[wp + 1u] = other; prev = w; w = nxt; continue;
    }
    u32 r = 2u; u32 ri = 0xFFFFFFFFu; u32 repl = 0u;
    while (r < sz) {
      u32 cand = arena[off + r];
      if (cand != lit && vals[cand] == (u8)1) { ri = r; repl = cand; break; }
      r = r + 1u;
    }
    if (ri == 0xFFFFFFFFu) { ok = false; break; }
    arena[off + slot] = repl; arena[off + ri] = lit;
    if (prev == 0xFFFFFFFFu) { whead[lit] = nxt; } else { wlink[prev << 1] = nxt; }
    wlink[wp] = whead[repl]; wlink[wp + 1u] = other; whead[repl] = w;
    w = nxt;
  }
  kitten_add_ticks(k, ticks + (visits >> 4));
  if (!ok) { return false; }
  vals[lit] = (u8)2; vals[lit ^ 1u] = (u8)1;
  return true;
}

void kitten_add_live_clause(FullHdr *h, u32 a, u32 b) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  if (k[K6H_STATUS] == 10u || k[K6H_LVL] != 0u) {
    kitten_backtrack(k, 0u);
    k[K6H_STATUS] = 0u;
  }
  if (k[K6H_INCONS] != 0u) { k[K6H_STATUS] = 20u; return; }
  u8 *vals = (u8 *)(k + (32u + 10u * mv));
  if (b == 0xFFFFFFFFu) {
    u8 va = vals[a];
    if (va == (u8)2) { k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return; }
    if (va == (u8)0) { kitten_assign(k, a, 0xFFFFFFFFu); }
    if (kitten_propagate(k) != 0xFFFFFFFFu) { k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; }
    return;
  }
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN];
  if (nc >= mc || off + 2u > k[K6H_ACAP]) { return; }
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc;
  arena[off] = a; arena[off + 1u] = b;
  k[K6H_ALEN] = off + 2u; cl_off[nc] = off; cl_sz[nc] = 2u;
  k[K6H_NC] = nc + 1u;
  kitten_watch_clause(k, nc, a, b);
  u8 va = vals[a]; u8 vb = vals[b];
  if (va == (u8)2) {
    if (vb == (u8)2) { k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return; }
    if (vb == (u8)0) { kitten_assign(k, b, nc); }
  } else if (vb == (u8)2 && va == (u8)0) {
    kitten_assign(k, a, nc);
  }
  if (kitten_propagate(k) != 0xFFFFFFFFu) { k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; }
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Kitten
