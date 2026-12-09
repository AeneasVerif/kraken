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

Mirrors upstream `kissat/src/kitten.c` (`16` live functions, DAG level `L0`):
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
- `kitten_flip_literal` (R4: `kitten_flip_literal`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Kitten

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! kitten "#include \"kissat_internal.h\"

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
  k[K6H_FAIL_CID] = 0xFFFFFFFFu;
  k[K6H_MAX_V] = mv; k[K6H_MAX_ORIG] = mv_cap * 3u; k[K6H_MAX_CL] = mc;
  k[K6H_ACAP] = (u32)(h->scratch_cap - (u64)(base + 32u + 15u * mv + (mv >> 1) + 6u * mc));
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
  u32 *wtail = whead + (mv << 1) + (mc << 2) + mc + mc;
  u32 nl = lim << 1;
  i = 0u;
  while (i < nl) { vals[i] = (u8)0; i = i + 1u; }
  i = 0u;
  while (i < nl) { whead[i] = 0xFFFFFFFFu; i = i + 1u; }
  i = 0u;
  while (i < nl) { wtail[i] = 0xFFFFFFFFu; i = i + 1u; }
  gu_hw[5] = 0u;
  if (nv == mv) { gu_hw[33] = 0u; }
  else if (prev_mv != mv) { gu_hw[33] = 0xFFFFFFFFu; }
  else if (hw < nv) { gu_hw[33] = nv; }
}

void kitten_watch_clause(u32 *k, u32 cid, u32 l0, u32 l1) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *wlink = whead + (mv << 1);
  u32 *cl_sz = wlink + (mc << 2) + mc;
  u32 *wtail = cl_sz + mc;
  u32 bf = ((cl_sz[cid] & K6_CL_SZ_MASK) == 2u) ? K6_BIN_FLAG : 0u;
  u32 w0 = cid << 1; u32 w1 = w0 | 1u;
  u32 w0p = w0 << 1; u32 w1p = w1 << 1;
  wlink[w0p] = 0xFFFFFFFFu; wlink[w0p + 1u] = l1 | bf;
  if (wtail[l0] == 0xFFFFFFFFu) { whead[l0] = w0; } else { wlink[wtail[l0] << 1] = w0; }
  wtail[l0] = w0;
  wlink[w1p] = 0xFFFFFFFFu; wlink[w1p + 1u] = l0 | bf;
  if (wtail[l1] == 0xFFFFFFFFu) { whead[l1] = w1; } else { wlink[wtail[l1] << 1] = w1; }
  wtail[l1] = w1;
}

void kitten_assign(u32 *k, u32 lit, u32 rsn_cid) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 v = lit >> 1; u32 te = k[K6H_TRL_END];
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv); u32 *trl = k + (32u + 5u * mv);
  u32 *flags = k + (32u + 6u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 klvl = k[K6H_LVL];
  vals[lit] = (u8)1; vals[lit ^ 1u] = (u8)2;
  lvl[v] = klvl;
  u32 stored_rsn = rsn_cid;
  if (klvl == 0u && rsn_cid != 0xFFFFFFFFu) {
    u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
    u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
    u32 rsz_raw = cl_sz[rsn_cid];
    if ((rsz_raw & K6_CL_SZ_MASK) > 1u) {
      u32 nc = k[K6H_NC]; u32 alen = k[K6H_ALEN]; u32 acap = k[K6H_ACAP];
      u32 rsz = rsz_raw & K6_CL_SZ_MASK; u32 roff = cl_off[rsn_cid];
      if (nc < mc && alen + rsz + 1u <= acap) {
        u32 nant = 0u;
        arena[alen + nant] = rsn_cid; nant = nant + 1u;
        u32 ri = 0u;
        while (ri < rsz) {
          u32 ol = arena[roff + ri];
          if (ol != lit) {
            u32 orsn = rsn[ol >> 1];
            if (orsn != 0xFFFFFFFFu && alen + nant + 1u < acap) {
              arena[alen + nant] = orsn; nant = nant + 1u;
            }
          }
          ri = ri + 1u;
        }
        arena[alen + nant] = lit;
        cl_off[nc] = alen + nant;
        u32 enc_na = (nant > 0xFFFFu) ? 0xFFFFu : nant;
        cl_sz[nc] = 1u | K6_CL_LEARNED | (enc_na << 16);
        k[K6H_ALEN] = alen + nant + 1u;
        k[K6H_NC] = nc + 1u;
        kitten_add_ticks(k, 1ULL);
        u32 *units = cl_sz + mc + (mv << 1);
        u32 nu = k[K6H_NUNITS];
        if (nu < mv) { units[nu] = nc; k[K6H_NUNITS] = nu + 1u; }
        stored_rsn = nc;
      }
    }
  }
  rsn[v] = stored_rsn;
  trl[te] = lit; k[K6H_TRL_END] = te + 1u;
  if (k[K6H_UNASS] > 0u) { k[K6H_UNASS] = k[K6H_UNASS] - 1u; }
  u32 fl = flags[v];
  flags[v] = ((lit & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
}

bool kitten_add_clause(FullHdr *h, u32 *lits, u32 sz) {
  u32 *gu_hw = (u32 *)h->glue_used;
  u32 hw = gu_hw[33];
  u32 miv = gu_hw[5];
  {
    u32 xi = 0u;
    while (xi < sz) {
      u32 xv = (lits[xi] >> 1) + 1u;
      if (xv > miv) { miv = xv; }
      if (hw != 0xFFFFFFFFu && xv > hw) { hw = xv; }
      xi = xi + 1u;
    }
    gu_hw[5] = miv;
    if (hw != 0xFFFFFFFFu) { gu_hw[33] = hw; }
  }
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return false; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  if (sz == 0u) { k[K6H_INCONS] = 1u; kitten_add_ticks(k, 1ULL); return true; }
  if (sz == 1u) {
    u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN];
    if (nc >= mc || off + 1u > k[K6H_ACAP]) { return false; }
    u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
    u32 *cl_sz = cl_off + mc;
    u32 *units = cl_sz + mc + (mv << 1);
    u32 *arena = cl_sz + mc + 3u * mv;
    arena[off] = lits[0];
    k[K6H_ALEN] = off + 1u;
    cl_off[nc] = off; cl_sz[nc] = 1u;
    k[K6H_NC] = nc + 1u;
    kitten_add_ticks(k, 1ULL);
    u32 nu = k[K6H_NUNITS];
    if (nu < mv) { units[nu] = nc; k[K6H_NUNITS] = nu + 1u; }
    return true;
  }
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN];
  if (nc >= mc || sz > K6_CL_SZ_MASK || off + sz > k[K6H_ACAP]) { return false; }
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc;
  u32 *arena = cl_sz + mc + 3u * mv;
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
  u32 mv0 = k[K6H_MAX_V];
  u32 mv5 = 5u * mv0;
  u32 *trl = k + (32u + mv5);
  u32 *vals_w = trl + mv5;
  u32 *whead = vals_w + (mv0 >> 1);
  u64 ticks = 0ULL;
  while (prop < te) {
    if (whead[trl[prop] ^ 1u] != 0xFFFFFFFFu) { break; }
    prop = prop + 1u;
    ticks = ticks + 1ULL;
  }
  if (prop >= te) {
    k[K6H_PROP] = prop;
    u64 cur_t = (u64)k[K6H_TICKS];
    u64 rem = 0xFFFFFFFFULL - cur_t;
    k[K6H_TICKS] = (ticks >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + ticks);
    return 0xFFFFFFFFu;
  }
  u32 mc = k[K6H_MAX_CL];
  u8 *vals = (u8 *)vals_w;
  u32 *wlink = whead + (mv0 << 1);
  u32 *cl_off = wlink + (mc << 2);
  u32 *cl_sz = cl_off + mc;
  u32 *wtail = cl_sz + mc;
  u32 *arena = wtail + 3u * mv0;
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
          u32 rw = nxt;
          while (rw != 0xFFFFFFFFu) { visits = visits + 1ULL; rw = wlink[rw << 1]; }
          k[K6H_PROP] = prop;
          k[K6H_TRL_END] = te;
          u64 cur_t = (u64)k[K6H_TICKS];
          u64 dt = ticks + (visits >> 4) + 1ULL;
          u64 rem = 0xFFFFFFFFULL - cur_t;
          k[K6H_TICKS] = (dt >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + dt);
          return cid;
        }
        if (bvv == (u8)0) {
          u32 klvl = k[K6H_LVL];
          if (klvl == 0u) {
            k[K6H_TRL_END] = te;
            kitten_assign(k, bv, cid);
            te = k[K6H_TRL_END];
          } else {
            u32 mv_u = k[K6H_MAX_V];
            u32 v = bv >> 1;
            vals[bv] = (u8)1; vals[bv ^ 1u] = (u8)2;
            k[32u + v] = klvl;
            k[32u + mv_u + v] = cid;
            trl[te] = bv; te = te + 1u;
            u32 unass = k[K6H_UNASS];
            if (unass > 0u) { k[K6H_UNASS] = unass - 1u; }
            u32 *flags = trl + mv_u;
            u32 fl = flags[v];
            flags[v] = ((bv & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
          }
        }
        prev = w; w = nxt; continue;
      }
      u32 off = cl_off[cid];
      u32 *cl = arena + off;
      u32 other = cl[0] ^ cl[1] ^ nl;
      ticks = ticks + 1ULL;
      u8 ov = vals[other];
      if (ov == (u8)1) { wlink[wp + 1u] = other; prev = w; w = nxt; continue; }
      u32 sz = cl_sz[cid] & K6_CL_SZ_MASK;
      u32 r = 2u; u32 ri = 0xFFFFFFFFu; u32 repl = 0u;
      while (r < sz) {
        u32 cand = cl[r];
        if (vals[cand] != (u8)2) { ri = r; repl = cand; break; }
        r = r + 1u;
      }
      if (ri != 0xFFFFFFFFu) {
        cl[0] = other; cl[1] = repl; cl[ri] = nl;
        if (prev == 0xFFFFFFFFu) { whead[nl] = nxt; } else { wlink[prev << 1] = nxt; }
        if (nxt == 0xFFFFFFFFu) { wtail[nl] = prev; }
        wlink[wp] = 0xFFFFFFFFu; wlink[wp + 1u] = other;
        if (wtail[repl] == 0xFFFFFFFFu) { whead[repl] = w; } else { wlink[wtail[repl] << 1] = w; }
        wtail[repl] = w;
        w = nxt; continue;
      }
      prev = w; w = nxt;
      if (ov == (u8)2) {
        u32 rw = nxt;
        while (rw != 0xFFFFFFFFu) { visits = visits + 1ULL; rw = wlink[rw << 1]; }
        k[K6H_PROP] = prop;
        k[K6H_TRL_END] = te;
        u64 cur_t = (u64)k[K6H_TICKS];
        u64 dt = ticks + (visits >> 4) + 1ULL;
        u64 rem = 0xFFFFFFFFULL - cur_t;
        k[K6H_TICKS] = (dt >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + dt);
        return cid;
      }
      if (ov == (u8)0) {
        u32 klvl = k[K6H_LVL];
        if (klvl == 0u) {
          k[K6H_TRL_END] = te;
          kitten_assign(k, other, cid);
          te = k[K6H_TRL_END];
        } else {
          u32 mv_u = k[K6H_MAX_V];
          u32 v = other >> 1;
          vals[other] = (u8)1; vals[other ^ 1u] = (u8)2;
          k[32u + v] = klvl;
          k[32u + mv_u + v] = cid;
          trl[te] = other; te = te + 1u;
          u32 unass = k[K6H_UNASS];
          if (unass > 0u) { k[K6H_UNASS] = unass - 1u; }
          u32 *flags = trl + mv_u;
          u32 fl = flags[v];
          flags[v] = ((other & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
        }
      }
    }
    ticks = ticks + (visits >> 4) + 1ULL;
  }
  k[K6H_PROP] = prop;
  k[K6H_TRL_END] = te;
  u64 cur_t = (u64)k[K6H_TICKS];
  u64 rem = 0xFFFFFFFFULL - cur_t;
  k[K6H_TICKS] = (ticks >= rem) ? 0xFFFFFFFFu : (u32)(cur_t + ticks);
  return 0xFFFFFFFFu;
}

void kitten_analyze_clause(u32 *k, u32 cid, u32 skip_v) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *rsn_arr = k + (32u + mv);
  u32 *flags = k + (32u + 6u * mv);
  u32 *ana = k + (32u + 7u * mv); u32 *kl = k + (32u + 8u * mv);
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  u32 clvl = k[K6H_LVL]; u32 off = cl_off[cid]; u32 sz = cl_sz[cid] & K6_CL_SZ_MASK;
  u32 nana = k[K6H_NANA]; u32 nkl = k[K6H_NKL]; u32 opn = k[K6H_OPEN];
  u32 nant = k[28]; u32 alen = k[K6H_ALEN]; u32 acap = k[K6H_ACAP];
  if (alen + nant < acap) { arena[alen + nant] = cid; nant = nant + 1u; }
  u32 i = 0u;
  while (i < sz) {
    u32 l = arena[off + i]; u32 v = l >> 1;
    if (v != skip_v) {
      u32 vlvl = lvl[v];
      if (vlvl > 0u) {
        if ((flags[v] & 2u) == 0u) {
          flags[v] = flags[v] | 2u;
          if (nana < mv) { ana[nana] = v; nana = nana + 1u; }
          if (vlvl == clvl) { opn = opn + 1u; }
          else if (nkl < mv) { kl[nkl] = l; nkl = nkl + 1u; }
        }
      } else {
        if ((flags[v] & 2u) == 0u) {
          flags[v] = flags[v] | 2u;
          if (nana < mv) { ana[nana] = v; nana = nana + 1u; }
          if (nkl < mv) { kl[nkl] = l; nkl = nkl + 1u; }
          u32 r0 = rsn_arr[v];
          if (r0 != 0xFFFFFFFFu && alen + nant < acap) {
            arena[alen + nant] = r0; nant = nant + 1u;
          }
        }
      }
    }
    i = i + 1u;
  }
  k[28] = nant;
  k[K6H_NANA] = nana; k[K6H_NKL] = nkl; k[K6H_OPEN] = opn;
}

bool kitten_analyze(u32 *k, u32 confl_cid) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *rsn_arr = k + (32u + mv); u32 *trl = k + (32u + 5u * mv);
  u32 *flags = k + (32u + 6u * mv); u32 *ana = k + (32u + 7u * mv);
  u32 *kl = k + (32u + 8u * mv);
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  k[K6H_NKL] = 1u; k[K6H_NANA] = 0u; k[K6H_OPEN] = 0u; k[28] = 0u;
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
  u32 nkl = k[K6H_NKL]; u32 jlvl = 0u; u32 i = 1u;
  while (i < nkl) {
    u32 l = kl[i]; u32 il = lvl[l >> 1];
    if (il > jlvl) {
      jlvl = il;
      if (i > 1u) { kl[i] = kl[1]; kl[1] = l; }
    }
    i = i + 1u;
  }
  ai = 0u; while (ai < nana) { kitten_move_to_front(k, ana[ai]); ai = ai + 1u; }
  u32 nant = k[28];
  u32 nc = k[K6H_NC]; u32 off = k[K6H_ALEN]; u32 cap = k[K6H_ACAP];
  if (nc >= mc || off + nant + nkl > cap) { return false; }
  u32 l_off = off + nant;
  i = 0u; while (i < nkl) { arena[l_off + i] = kl[i]; i = i + 1u; }
  k[K6H_ALEN] = l_off + nkl;
  cl_off[nc] = l_off;
  u32 enc_na = (nant > 0xFFFFu) ? 0xFFFFu : nant;
  cl_sz[nc] = nkl | K6_CL_LEARNED | (enc_na << 16);
  k[K6H_NC] = nc + 1u;
  kitten_add_ticks(k, 1ULL);
  kitten_backtrack(k, jlvl);
  if (nkl == 1u) {
    u32 *units = cl_sz + mc + (mv << 1);
    u32 nu = k[K6H_NUNITS];
    if (nu < mv) { units[nu] = nc; k[K6H_NUNITS] = nu + 1u; }
    kitten_assign(k, uip, nc);
    return true;
  }
  kitten_watch_clause(k, nc, kl[0], kl[1]);
  kitten_assign(k, uip, nc);
  return true;
}

u32 kitten_record_inconsistent_cid(u32 *k, u32 confl) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *rsn_arr = k + (32u + mv);
  u32 *flags = k + (32u + 6u * mv); u32 *ana = k + (32u + 7u * mv);
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  u32 nc = k[K6H_NC]; u32 alen = k[K6H_ALEN]; u32 acap = k[K6H_ACAP];
  if (nc >= mc || confl == 0xFFFFFFFFu) { return confl; }
  u32 nana = 0u; u32 next = 0u; u32 nant = 0u;
  u32 cref = confl;
  while (cref != 0xFFFFFFFFu) {
    if (alen + nant < acap) { arena[alen + nant] = cref; nant = nant + 1u; }
    u32 off = cl_off[cref]; u32 sz = cl_sz[cref] & K6_CL_SZ_MASK;
    u32 i = 0u;
    while (i < sz) {
      u32 lv = arena[off + i] >> 1;
      if (lvl[lv] == 0u && (flags[lv] & 2u) == 0u) {
        flags[lv] = flags[lv] | 2u;
        if (nana < mv) { ana[nana] = lv; nana = nana + 1u; }
      }
      i = i + 1u;
    }
    if (next >= nana) { break; }
    cref = rsn_arr[ana[next]];
    next = next + 1u;
  }
  u32 ai = 0u;
  while (ai < nana) { flags[ana[ai]] = flags[ana[ai]] & (~2u); ai = ai + 1u; }
  cl_off[nc] = alen + nant;
  u32 enc_na = (nant > 0xFFFFu) ? 0xFFFFu : nant;
  cl_sz[nc] = 0u | K6_CL_LEARNED | (enc_na << 16);
  k[K6H_ALEN] = alen + nant;
  k[K6H_NC] = nc + 1u;
  if (k[K6H_TICKS] < 0xFFFFFFFFu) { k[K6H_TICKS] = k[K6H_TICKS] + 1u; }
  return nc;
}

u32 kitten_compute_failing_cid(u32 *k, u32 fail_lit) {
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *lvl = k + 32u; u32 *rsn_arr = k + (32u + mv);
  u32 *trl = k + (32u + 5u * mv); u32 *flags = k + (32u + 6u * mv);
  u32 *ana = k + (32u + 7u * mv); u32 *kl = k + (32u + 8u * mv);
  u32 *assump = k + (32u + 9u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  u32 na = k[K6H_NASSUMP];
  u32 f_unit = 0xFFFFFFFFu; u32 f_clash = 0xFFFFFFFFu; u32 f_first = fail_lit;
  u32 ad = 0u;
  while (ad < na) {
    u32 al = assump[ad]; ad = ad + 1u;
    if (vals[al] != (u8)2) { continue; }
    if (f_first == 0xFFFFFFFFu) { f_first = al; }
    u32 av = al >> 1;
    if (lvl[av] == 0u) { f_unit = al; break; }
    if (f_clash == 0xFFFFFFFFu && rsn_arr[av] == 0xFFFFFFFFu) { f_clash = al; }
  }
  u32 failed = (f_unit != 0xFFFFFFFFu) ? f_unit : ((f_clash != 0xFFFFFFFFu) ? f_clash : f_first);
  if (failed == 0xFFFFFFFFu) { return 0xFFFFFFFFu; }
  if (f_unit != 0xFFFFFFFFu) { return rsn_arr[failed >> 1]; }
  if (f_clash != 0xFFFFFFFFu) { return 0xFFFFFFFFu; }
  u32 fv = failed >> 1;
  flags[fv] = flags[fv] | 2u;
  ana[0] = fv;
  u32 nana = 1u; u32 opn = 1u; u32 nkl = 1u;
  kl[0] = failed ^ 1u;
  u32 nc = k[K6H_NC]; u32 alen = k[K6H_ALEN]; u32 acap = k[K6H_ACAP];
  u32 nant = 0u;
  u32 tidx = k[K6H_TRL_END];
  u32 work_s = 0u;
  while (opn > 0u) {
    if (tidx == 0u) { break; }
    tidx = tidx - 1u;
    u32 p = trl[tidx]; u32 pv = p >> 1;
    if ((flags[pv] & 2u) == 0u) { continue; }
    opn = opn - 1u;
    u32 rsn = rsn_arr[pv];
    if (rsn == 0xFFFFFFFFu) {
      if (nkl < mv) {
        kl[nkl] = (vals[pv << 1] == (u8)2) ? (pv << 1) : ((pv << 1) | 1u); nkl = nkl + 1u;
      }
    } else {
      if (alen + nant < acap) { arena[alen + nant] = rsn; nant = nant + 1u; }
      u32 off = cl_off[rsn]; u32 sz = cl_sz[rsn] & K6_CL_SZ_MASK;
      u32 i = 0u;
      while (i < sz) {
        u32 ov = arena[off + i] >> 1;
        if ((flags[ov] & 2u) == 0u) {
          flags[ov] = flags[ov] | 2u;
          if (nana < mv) { ana[nana] = ov; nana = nana + 1u; }
          if (lvl[ov] > 0u) { opn = opn + 1u; }
          else {
            u32 r0 = rsn_arr[ov];
            if (r0 == 0xFFFFFFFFu) {
              if (nkl < mv) {
                kl[nkl] = (vals[ov << 1] == (u8)2) ? (ov << 1) : ((ov << 1) | 1u); nkl = nkl + 1u;
              }
            } else if (alen + nant < acap) {
              arena[alen + nant] = r0; nant = nant + 1u;
            }
          }
        }
        i = i + 1u;
      }
    }
  }
  (void)work_s;
  u32 ai = 0u;
  while (ai < nana) { flags[ana[ai]] = flags[ana[ai]] & (~2u); ai = ai + 1u; }
  if (nant == 0u) { return 0xFFFFFFFFu; }
  if (nant == 1u) { return arena[alen]; }
  if (nc >= mc || alen + nant + nkl > acap) { return arena[alen]; }
  u32 l_off = alen + nant;
  u32 i = 0u; while (i < nkl) { arena[l_off + i] = kl[i]; i = i + 1u; }
  cl_off[nc] = l_off;
  u32 enc_na = (nant > 0xFFFFu) ? 0xFFFFu : nant;
  cl_sz[nc] = nkl | K6_CL_LEARNED | (enc_na << 16);
  k[K6H_ALEN] = l_off + nkl;
  k[K6H_NC] = nc + 1u;
  kitten_add_ticks(k, 1ULL);
  if (nkl == 1u) {
    u32 *units = cl_sz + mc + (mv << 1);
    u32 nu = k[K6H_NUNITS];
    if (nu < mv) { units[nu] = nc; k[K6H_NUNITS] = nu + 1u; }
  } else {
    u32 *whead = k + (32u + 10u * mv + (mv >> 1));
    u32 *wlink = whead + (mv << 1);
    u32 *wtail = cl_sz + mc;
    u32 bf = (nkl == 2u) ? K6_BIN_FLAG : 0u;
    u32 l0 = kl[0]; u32 l1 = kl[1];
    u32 w0 = nc << 1; u32 w1 = w0 | 1u;
    u32 w0p = w0 << 1; u32 w1p = w1 << 1;
    wlink[w0p] = 0xFFFFFFFFu; wlink[w0p + 1u] = l1 | bf;
    if (wtail[l0] == 0xFFFFFFFFu) { whead[l0] = w0; } else { wlink[wtail[l0] << 1] = w0; }
    wtail[l0] = w0;
    wlink[w1p] = 0xFFFFFFFFu; wlink[w1p + 1u] = l0 | bf;
    if (wtail[l1] == 0xFFFFFFFFu) { whead[l1] = w1; } else { wlink[wtail[l1] << 1] = w1; }
    wtail[l1] = w1;
  }
  return nc;
}

u32 kitten_save_core_to_top(FullHdr *h, u32 top_end) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return 0u; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 rref = k[K6H_FAIL_CID];
  if (rref == 0xFFFFFFFFu) { return 0u; }
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *arena = cl_sz + mc + 3u * mv;
  u32 alen = k[K6H_ALEN];
  if (top_end <= alen + 4u) { return 0u; }
  u32 core_cnt = 0u;
  u32 sp = alen;
  arena[sp] = rref; sp = sp + 1u;
  u32 wr = top_end;
  while (sp > alen) {
    sp = sp - 1u;
    u32 cid = arena[sp];
    if (cid == 0xFFFFFFFFu) {
      if (sp == alen) { break; }
      sp = sp - 1u;
      u32 dc = arena[sp];
      if ((cl_sz[dc] & K6_CL_CORE) == 0u) {
        if (wr > sp + 1u) {
        // -- local bugfix: (cyber-v2 P2 C18) mark K6_CL_CORE only when room exists to copy.
          cl_sz[dc] = cl_sz[dc] | K6_CL_CORE;
          wr = wr - 1u; arena[wr] = dc; core_cnt = core_cnt + 1u;
        }
      }
    } else {
      u32 csz_raw = cl_sz[cid];
      if ((csz_raw & K6_CL_CORE) != 0u) { continue; }
      if (sp + 2u >= wr) { break; }
      arena[sp] = cid; sp = sp + 1u;
      arena[sp] = 0xFFFFFFFFu; sp = sp + 1u;
      if ((csz_raw & K6_CL_LEARNED) != 0u) {
        u32 nant = csz_raw >> 16;
        u32 aoff = cl_off[cid] - nant;
        u32 ai = 0u;
        while (ai < nant && sp + 1u < wr) {
          u32 dc = arena[aoff + ai];
          if ((cl_sz[dc] & K6_CL_CORE) == 0u) {
            arena[sp] = dc; sp = sp + 1u;
          }
          ai = ai + 1u;
        }
      }
    }
  }

  u32 ci = 0u;
  while (ci < core_cnt) {
    u32 dc = arena[wr + ci];
    cl_sz[dc] = cl_sz[dc] & (~K6_CL_CORE);
    ci = ci + 1u;
  }
  return core_cnt;
}

u64 kitten_solve(FullHdr *h, u64 tick_lim) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return 0ULL; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL];
  u32 nv = k[K6H_NV];
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv);
  u32 *qprev = k + (32u + 2u * mv); u32 *qst = k + (32u + 4u * mv);
  u32 *trl = k + (32u + 5u * mv); u32 *flags = k + (32u + 6u * mv);
  u32 *assump = k + (32u + 9u * mv); u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc;
  u32 *units = cl_sz + mc + (mv << 1);
  u32 *arena = cl_sz + mc + 3u * mv;

  u32 best_v = k[K6H_QSEARCH];
  u32 best_st = (best_v < nv) ? qst[best_v] : 0u;
  u32 te = k[K6H_TRL_END];
  u32 ti = 0u;
  while (ti < te) {
    u32 lit = trl[ti]; u32 v = lit >> 1; ti = ti + 1u;
    if (vals[lit] != (u8)0) {
      vals[lit] = (u8)0; vals[lit ^ 1u] = (u8)0;
      lvl[v] = 0u; rsn[v] = 0xFFFFFFFFu;
      k[K6H_UNASS] = k[K6H_UNASS] + 1u;
      if (qst[v] > best_st) { best_st = qst[v]; best_v = v; }
    }
  }
  u32 nunits = k[K6H_NUNITS];
  u32 ui = 0u;
  while (ui < nunits) {
    u32 uc = units[ui]; ui = ui + 1u;
    u32 u = arena[cl_off[uc]]; u32 uv = u >> 1;
    if (vals[u] > (u8)0) {
      vals[u] = (u8)0; vals[u ^ 1u] = (u8)0;
      lvl[uv] = 0u; rsn[uv] = 0xFFFFFFFFu;
      k[K6H_UNASS] = k[K6H_UNASS] + 1u;
      if (qst[uv] > best_st) { best_st = qst[uv]; best_v = uv; }
    }
  }
  k[K6H_QSEARCH] = best_v; k[K6H_TRL_END] = 0u; k[K6H_PROP] = 0u; k[K6H_LVL] = 0u;
  k[K6H_STATUS] = 0u;
  // -- local bugfix: (kitten.c:2129 UPBUG-3 + P2 C17) uses 0xFFFFFFFFu inconsistent sentinel
  // and checks K6H_INCONS before clearing K6H_FAIL_CID (01f30e14b).
  if (k[K6H_INCONS] != 0u) { k[K6H_STATUS] = 20u; return 20ULL; }
  k[K6H_FAIL_CID] = 0xFFFFFFFFu;
  u64 cur_t = (u64)k[K6H_TICKS];
  u64 rem_t = 0xFFFFFFFFULL - cur_t;
  u32 tlim = (tick_lim >= rem_t) ? 0xFFFFFFFFu : (u32)(cur_t + tick_lim);
  k[K6H_TICK_LIM] = tlim;

  ui = 0u;
  while (ui < nunits) {
    u32 uc = units[ui]; ui = ui + 1u;
    u32 u = arena[cl_off[uc]]; u8 val = vals[u];
    if (val == (u8)1) { continue; }
    if (val == (u8)2) {
      k[K6H_FAIL_CID] = kitten_record_inconsistent_cid(k, uc);
      k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return 20ULL;
    }
    kitten_assign(k, u, uc);
  }
  u32 confl = kitten_propagate(k);
  if (confl != 0xFFFFFFFFu) {
    k[K6H_FAIL_CID] = kitten_record_inconsistent_cid(k, confl); k[K6H_INCONS] = 1u;
    k[K6H_STATUS] = 20u; return 20ULL;
  }
  u32 na = k[K6H_NASSUMP]; u32 phase = k[K6H_PHASE];
  u64 fuel = h->fuel;
  while (fuel > 0ULL) {
    fuel = fuel - 1ULL;
    if (confl != 0xFFFFFFFFu) {
      if (k[K6H_LVL] == 0u) {
        h->fuel = fuel; k[K6H_FAIL_CID] = kitten_record_inconsistent_cid(k, confl);
        k[K6H_INCONS] = 1u; k[K6H_STATUS] = 20u; return 20ULL;
      }
      if (!kitten_analyze(k, confl)) { h->fuel = fuel; k[K6H_STATUS] = 0u; return 0ULL; }
      confl = kitten_propagate(k);
      continue;
    }
    u32 dec_lit = 0xFFFFFFFFu;
    while (k[K6H_LVL] < na) {
      u32 a = assump[k[K6H_LVL]]; u8 av = vals[a];
      if (av == (u8)2) {
        k[K6H_FAIL_CID] = kitten_compute_failing_cid(k, a);
        h->fuel = fuel; k[K6H_STATUS] = 20u; return 20ULL;
      } else if (av == (u8)1) {
        k[K6H_LVL] = k[K6H_LVL] + 1u;
      } else {
        dec_lit = a; break;
      }
    }
    if (k[K6H_UNASS] == 0u) { h->fuel = fuel; k[K6H_STATUS] = 10u; return 10ULL; }
    if (k[K6H_TICKS] >= tlim) { break; }
    if (dec_lit != 0xFFFFFFFFu) {
      k[K6H_LVL] = k[K6H_LVL] + 1u; kitten_assign(k, dec_lit, 0xFFFFFFFFu);
      confl = kitten_propagate(k); continue;
    }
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
  if (k[K6H_STATUS] != 10u || v >= k[K6H_NV] || vals[lit] == (u8)0 || lvl[v] == 0u) {
    return false;
  }
  if (vals[lit] == (u8)2) { lit = lit ^ 1u; }
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *wlink = whead + (mv << 1);
  u32 *cl_off = wlink + (mc << 2);
  u32 *cl_sz = cl_off + mc;
  u32 *wtail = cl_sz + mc;
  u32 *arena = cl_sz + mc + 3u * mv;
  u32 w = whead[lit]; u32 prev = 0xFFFFFFFFu;
  u64 visits = 0ULL; u64 ticks = 1ULL; bool ok = true;
  while (w != 0xFFFFFFFFu) {
    u32 wp = w << 1;
    u32 nxt = wlink[wp]; u32 wb = wlink[wp + 1u];
    visits = visits + 1ULL;
    u32 bv = wb & K6_LIT_MASK;
    if (bv != lit && vals[bv] == (u8)1) { prev = w; w = nxt; continue; }
    ticks = ticks + 1ULL;
    if ((wb & K6_BIN_FLAG) != 0u) {
      u32 rw = nxt;
      while (rw != 0xFFFFFFFFu) { visits = visits + 1ULL; rw = wlink[rw << 1]; }
      ok = false; break;
    }
    u32 cid = w >> 1; u32 off = cl_off[cid]; u32 sz = cl_sz[cid] & K6_CL_SZ_MASK;
    u32 other = arena[off] ^ arena[off + 1u] ^ lit;
    if (other != lit && vals[other] == (u8)1) {
      prev = w; w = nxt; continue;
    }
    u32 r = 2u; u32 ri = 0xFFFFFFFFu; u32 repl = 0u;
    while (r < sz) {
      u32 cand = arena[off + r];
      if (cand != lit && vals[cand] == (u8)1) { ri = r; repl = cand; break; }
      r = r + 1u;
    }
    if (ri == 0xFFFFFFFFu) {
      u32 rw = nxt;
      while (rw != 0xFFFFFFFFu) { visits = visits + 1ULL; rw = wlink[rw << 1]; }
      ok = false; break;
    }
    arena[off] = other; arena[off + 1u] = repl; arena[off + ri] = lit;
    if (prev == 0xFFFFFFFFu) { whead[lit] = nxt; } else { wlink[prev << 1] = nxt; }
    if (nxt == 0xFFFFFFFFu) { wtail[lit] = prev; }
    wlink[wp] = 0xFFFFFFFFu; wlink[wp + 1u] = other;
    if (wtail[repl] == 0xFFFFFFFFu) { whead[repl] = w; } else { wlink[wtail[repl] << 1] = w; }
    wtail[repl] = w;
    w = nxt;
  }
  kitten_add_ticks(k, ticks + (visits >> 4));
  if (!ok) { return false; }
  vals[lit] = (u8)2; vals[lit ^ 1u] = (u8)1;
  return true;
}
"

kissat_c0! (postlude := false) k3 "#include \"kissat_internal.h\"
extern u64 kitten_max_vars(u64 cap);
extern void kitten_watch_clause(u32 *k, u32 cid, u32 l0, u32 l1);

u32 kitten_shrink_to_clausal_core(FullHdr *h, u32 n_orig, u32 top_off, u32 core_cnt) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return 0u; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL]; u32 nv = k[K6H_NV];
  u32 *lvl = k + 32u; u32 *rsn = k + (32u + mv);
  u8 *vals = (u8 *)(k + (32u + 10u * mv));
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *cl_off = k + (32u + 12u * mv + (mv >> 1) + (mc << 2));
  u32 *cl_sz = cl_off + mc; u32 *wtail = cl_sz + mc;
  u32 *units = cl_sz + mc + (mv << 1); u32 *arena = cl_sz + mc + 3u * mv;
  if (n_orig > k[K6H_NC]) { n_orig = k[K6H_NC]; }
  u32 ci = 0u;
  while (ci < core_cnt) {
    u32 dc = arena[top_off + ci];
    if (dc < n_orig) { cl_sz[dc] = cl_sz[dc] | K6_CL_CORE; }
    ci = ci + 1u;
  }
  u32 i = 0u;
  while (i < nv) { lvl[i] = 0u; rsn[i] = 0xFFFFFFFFu; i = i + 1u; }
  u32 nl = nv << 1;
  i = 0u; while (i < nl) { vals[i] = (u8)0; i = i + 1u; }
  i = 0u; while (i < nl) { whead[i] = 0xFFFFFFFFu; i = i + 1u; }
  i = 0u; while (i < nl) { wtail[i] = 0xFFFFFFFFu; i = i + 1u; }
  k[K6H_LVL] = 0u; k[K6H_PROP] = 0u; k[K6H_TRL_END] = 0u; k[K6H_UNASS] = nv;
  k[K6H_QSEARCH] = k[K6H_QLAST];
  k[K6H_INCONS] = 0u; k[K6H_FAIL_CID] = 0xFFFFFFFFu; k[K6H_STATUS] = 0u;
  k[K6H_NKL] = 0u; k[K6H_NANA] = 0u;
  k[K6H_NUNITS] = 0u; k[K6H_NC] = 0u; k[K6H_ALEN] = 0u;
  u32 new_nc = 0u; u32 dst = 0u; u32 nu = 0u; u32 cid = 0u;
  while (cid < n_orig) {
    u32 raw = cl_sz[cid];
    if ((raw & K6_CL_CORE) != 0u) {
      u32 sz = raw & K6_CL_SZ_MASK; u32 src = cl_off[cid];
      if (dst != src) {
        u32 m = 0u;
        while (m < sz) { arena[dst + m] = arena[src + m]; m = m + 1u; }
      }
      cl_off[new_nc] = dst; cl_sz[new_nc] = sz;
      k[K6H_ALEN] = dst + sz; k[K6H_NC] = new_nc + 1u;
      if (sz == 1u) {
        if (nu < mv) { units[nu] = new_nc; nu = nu + 1u; k[K6H_NUNITS] = nu; }
      } else if (sz >= 2u) {
        kitten_watch_clause(k, new_nc, arena[dst], arena[dst + 1u]);
      }
      new_nc = new_nc + 1u; dst = dst + sz;
    }
    cid = cid + 1u;
  }
  return new_nc;
}

void kitten_shuffle_clauses(FullHdr *h, u64 seed) {
  u32 mv_cap = (u32)kitten_max_vars(h->scratch_cap);
  if (mv_cap == 0u) { return; }
  u32 *k = ((u32 *)h->scratch_buf) + (1280u + (mv_cap << 1));
  u32 mv = k[K6H_MAX_V]; u32 mc = k[K6H_MAX_CL]; u32 nv = k[K6H_NV];
  if (nv == 0u) { return; }
  u32 *qprev = k + (32u + 2u * mv); u32 *qnext = k + (32u + 3u * mv);
  u32 *qst = k + (32u + 4u * mv);
  u32 *whead = k + (32u + 10u * mv + (mv >> 1));
  u32 *wlink = whead + (mv << 1);
  u32 *cl_off = wlink + (mc << 2); u32 *cl_sz = cl_off + mc; u32 *wtail = cl_sz + mc;
  u32 *units = cl_sz + mc + (mv << 1); u32 *arena = cl_sz + mc + 3u * mv;
  u64 rng = seed;
  u32 qs = 0u;
  while (qs < nv) {
    rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
    u32 idx = (u32)(((u64)nv * (rng >> 32)) >> 32);
    u32 pv = qprev[idx]; u32 nx = qnext[idx];
    if (pv < nv) { qnext[pv] = nx; } else { k[K6H_QFIRST] = nx; }
    if (nx < nv) { qprev[nx] = pv; } else { k[K6H_QLAST] = pv; }
    u32 ol = k[K6H_QLAST];
    qprev[idx] = ol; qnext[idx] = 0xFFFFFFFFu;
    if (ol < nv) { qnext[ol] = idx; } else { k[K6H_QFIRST] = idx; }
    k[K6H_QLAST] = idx;
    u32 st = k[K6H_QSTAMP] + 1u;
    k[K6H_QSTAMP] = st; qst[idx] = st;
    qs = qs + 1u;
  }
  k[K6H_QSEARCH] = k[K6H_QLAST];
  u32 alen = k[K6H_ALEN]; u32 room = k[K6H_ACAP] - alen;
  u32 nl = nv << 1; u32 lit = 0u;
  while (lit < nl) {
    u32 w = whead[lit]; u32 cnt = 0u;
    while (w != 0xFFFFFFFFu && cnt < room) {
      arena[alen + cnt] = w; cnt = cnt + 1u; w = wlink[w << 1];
    }
    if (w == 0xFFFFFFFFu && cnt > 1u) {
      u32 kk = 0u;
      while (kk < cnt) {
        u32 j = 0u;
        if (kk != 0u) {
          rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
          // -- suspected bug: (upstream kitten.c:765 C09) j < kk gives Sattolo derangement
          // bias (j == kk impossible) instead of Fisher-Yates [0..kk].
          j = (u32)(((u64)kk * (rng >> 32)) >> 32);
        }
        if (j != kk) {
          u32 t = arena[alen + kk]; arena[alen + kk] = arena[alen + j]; arena[alen + j] = t;
        }
        kk = kk + 1u;
      }
      u32 first_w = arena[alen];
      whead[lit] = first_w;
      u32 prev_w = first_w; kk = 1u;
      while (kk < cnt) {
        u32 cur_w = arena[alen + kk];
        wlink[prev_w << 1] = cur_w; prev_w = cur_w; kk = kk + 1u;
      }
      wlink[prev_w << 1] = 0xFFFFFFFFu; wtail[lit] = prev_w;
    }
    lit = lit + 1u;
  }
  u32 nunits = k[K6H_NUNITS]; u32 ui = 0u;
  while (ui < nunits) {
    u32 j = 0u;
    if (ui != 0u) {
      rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
      // -- suspected bug: (upstream kitten.c:783 C09) j < ui gives Sattolo derangement
      // bias (j == ui impossible) instead of Fisher-Yates [0..ui].
      j = (u32)(((u64)ui * (rng >> 32)) >> 32);
    }
    if (j != ui) { u32 t = units[ui]; units[ui] = units[j]; units[j] = t; }
    ui = ui + 1u;
  }
}
"

end

public theorem kitten_shrink_to_clausal_core_wf :
    Func.Wf kitten_shrink_to_clausal_core_body := by
  kissat_wf_reify

public theorem kitten_shuffle_clauses_wf :
    Func.Wf kitten_shuffle_clauses_body := by
  kissat_wf_reify

public theorem k3_fns_wf : ∀ f ∈ k3_fns, f.Wf :=
  fns_wf_cons kitten_shrink_to_clausal_core_wf
    (fns_wf_cons kitten_shuffle_clauses_wf fns_wf_nil)

end LeanQbe.T.Examples.Kissat.Src.Kitten
