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
# Kissat C0 Semantic Gate Definition Extraction via Kitten (`Src/Definition.lean`)

Mirrors upstream `kissat/src/definition.c` (`26` live functions, DAG level `L2`):
- `kissat_def_certify_unit` (R4: `kissat_def_certify_unit`)
- `kissat_def_kitten_max_vars` (R4: `kissat_def_kitten_max_vars`)
- `kissat_def_kitten_add_ticks` (R4: `kissat_def_kitten_add_ticks`)
- `kissat_def_kitten_watch` (R4: `kissat_def_kitten_watch`)
- `kissat_def_kitten_assign` (R4: `kissat_def_kitten_assign`)
- `kissat_def_kitten_mtf` (R4: `kissat_def_kitten_mtf`)
- `kissat_def_kitten_backtrack` (R4: `kissat_def_kitten_backtrack`)
- `kissat_def_kitten_propagate` (R4: `kissat_def_kitten_propagate`)
- `kissat_def_kitten_analyze_clause` (R4: `kissat_def_kitten_analyze_clause`)
- `kissat_def_kitten_analyze` (R4: `kissat_def_kitten_analyze`)
- `kissat_def_kitten_solve` (R4: `kissat_def_kitten_solve`)
- `kissat_def_kitten_core` (R4: `kissat_def_kitten_core`)
- `kissat_def_kitten_extract_and_solve` (R4: `kissat_def_kitten_extract_and_solve`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! definition "#include \"kissat_internal.h\"
// -- intentional deviation: KM_CORE_FID (0x80000000u) kept pass-local (KM_CORE_M7 deleted in
// 5ecd798af); excluded from kissat_internal.h to preserve compiled ASTs.
#define KM_CORE_FID           0x80000000u
#define KM_CORE               0x80000000u

extern void kissat_assign_at_level(FullHdr *h, u32 lit, u32 rsn, u32 alvl);
extern u64 kitten_max_vars(u64 cap);
extern void kitten_init(FullHdr *h, u32 nv);
extern bool kitten_add_clause(FullHdr *h, u32 *lits, u32 sz);
extern u64 kitten_solve(FullHdr *h, u64 tick_lim);
extern bool kissat_find_equivalence_gate_dir(FullHdr *h, u32 np, u32 nn, bool swap);
extern bool kissat_find_and_gate(FullHdr *h, u32 lit, u32 lit_n, u32 opp_n);
extern bool kissat_find_ite_gate_side(FullHdr *h, u32 v, u32 np, u32 nn, bool neg);

bool kissat_def_certify_unit(
    FullHdr *h, u32 v, u32 unit, u32 side_off, u32 side_cnt, u32 side_mask) { (void)v;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *exp = (u32 *)h->wsort;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 mv_sw = (u32)kitten_max_vars(h->scratch_cap);
  u32 max_csz = (h->max_vars < 65535ULL) ? (u32)h->max_vars : 65535u;
  u32 nv = 0u;
  bool direct_entail = false;
  bool abort_c = false;
  u32 idx = 0u;
  while (idx < side_cnt && !direct_entail && !abort_c) {
    if (((scr[side_mask + (idx >> 5)] >> (idx & 31u)) & 1u) != 0u) {
      u32 w = scr[side_off + idx];
      if ((w & PW_BIN_FLAG) != 0u) {
        u32 l = w & PW_LIT_MASK;
        i8 lv_val = vals[l];
        if (lv_val < (i8)0) { direct_entail = true; break; }
        if (lv_val == (i8)0) {
          u32 lv = l >> 1;
          if (tmk[lv] == 0u) {
            if (nv >= mv_sw || (u64)nv >= h->cur_vars) { abort_c = true; break; }
            exp[nv] = lv; nv = nv + 1u; tmk[lv] = nv;
          }
        }
      } else {
        u32 sz = ar[(u64)w + 2ULL];
        bool sat = false; u32 csz = 0u; u32 m = 0u;
        while (m < sz) {
          u32 l = ar[(u64)w + 3ULL + (u64)m];
          if (l != unit) {
            i8 lv_val = vals[l];
            if (lv_val > (i8)0) { sat = true; break; }
            if (lv_val == (i8)0) {
              u32 lv = l >> 1;
              if (tmk[lv] == 0u) {
                if (nv >= mv_sw || (u64)nv >= h->cur_vars) { abort_c = true; break; }
                exp[nv] = lv; nv = nv + 1u; tmk[lv] = nv;
              }
              csz = csz + 1u;
            }
          }
          m = m + 1u;
        }
        if (abort_c) { break; }
        if (!sat) {
          if (csz == 0u) { direct_entail = true; break; }
          if (csz > max_csz) { abort_c = true; break; }
        }
      }
    }
    idx = idx + 1u;
  }
  if (direct_entail) {
    u32 ci = 0u; while (ci < nv) { tmk[exp[ci]] = 0u; ci = ci + 1u; }
    i8 uv = vals[unit];
    if (uv < (i8)0) { h->inconsistent = 1ULL; }
    else if (uv == (i8)0) { kissat_assign_at_level(h, unit, 0xFFFFFFFFu, 0u); }
    return true;
  }
  if (abort_c || nv == 0u || mv_sw == 0u || 1280u + (mv_sw << 1) < 4192u) {
    u32 ci = 0u; while (ci < nv) { tmk[exp[ci]] = 0u; ci = ci + 1u; }
    return false;
  }
  ((u32 *)h->glue_used)[33] = 0xFFFFFFFFu;
  kitten_init(h, nv);
  bool ok = true;
  idx = 0u;
  while (idx < side_cnt && ok) {
    if (((scr[side_mask + (idx >> 5)] >> (idx & 31u)) & 1u) != 0u) {
      u32 w = scr[side_off + idx];
      if ((w & PW_BIN_FLAG) != 0u) {
        u32 l = w & PW_LIT_MASK;
        if (vals[l] == (i8)0) {
          u32 loc = tmk[l >> 1];
          if (loc == 0u || loc > nv) { ok = false; break; }
          tmp[0] = ((loc - 1u) << 1) | (l & 1u);
          if (!kitten_add_clause(h, tmp, 1u)) { ok = false; break; }
        }
      } else {
        u32 sz = ar[(u64)w + 2ULL];
        bool sat = false; u32 csz = 0u; u32 m = 0u;
        while (m < sz) {
          u32 l = ar[(u64)w + 3ULL + (u64)m];
          if (l != unit) {
            i8 lv_val = vals[l];
            if (lv_val > (i8)0) { sat = true; break; }
            if (lv_val == (i8)0) {
              u32 loc = tmk[l >> 1];
              if (loc == 0u || loc > nv || csz >= max_csz) { ok = false; break; }
              tmp[csz] = ((loc - 1u) << 1) | (l & 1u); csz = csz + 1u;
            }
          }
          m = m + 1u;
        }
        if (!ok) { break; }
        if (!sat) {
          if (!kitten_add_clause(h, tmp, csz)) { ok = false; break; }
        }
      }
    }
    idx = idx + 1u;
  }
  u32 ci = 0u; while (ci < nv) { tmk[exp[ci]] = 0u; ci = ci + 1u; }
  if (!ok) { return false; }
  if (kitten_solve(h, (u64)FID_K6_TICK_P1) != 20ULL) { return false; }
  i8 uv = vals[unit];
  if (uv < (i8)0) { h->inconsistent = 1ULL; }
  else if (uv == (i8)0) { kissat_assign_at_level(h, unit, 0xFFFFFFFFu, 0u); }
  return true;
}

u64 kissat_def_kitten_max_vars(u64 cap) {
  if (cap < FID_K6_MIN_SCR) { return 0ULL; }
  if (cap >= 524288ULL) { return FID_K6_MAX_V; }
  u64 raw = ((cap - 4224ULL) / 64ULL) & 0xFFFFFFFFFFFFFFC0ULL;
  if (raw < 256ULL) { return 256ULL; }
  if (raw > FID_K6_MAX_V) { return FID_K6_MAX_V; }
  return raw;
}

void kissat_def_kitten_add_ticks(FullHdr *h, u64 delta) {
  u32 *scr = (u32 *)h->scratch_buf;
  u64 cur = (u64)scr[FKH_TICKS];
  u64 rem = 0xFFFFFFFFULL - cur;
  scr[FKH_TICKS] = (delta >= rem) ? 0xFFFFFFFFu : (u32)(cur + delta);
}

void kissat_def_kitten_watch(FullHdr *h, u32 cid, u32 l0, u32 l1, u32 sz) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 mc = mv << 2;
  if (mv < 256u || mv > 8192u || cid >= mc || l0 >= (mv << 1) || l1 >= (mv << 1)) { return; }
  u32 o_whead = 4224u + 11u * mv;
  u32 o_wnext = 4224u + 13u * mv;
  u32 o_wblit = 4224u + 21u * mv;
  u32 o_wtail = 4224u + 45u * mv;
  u32 bf = (sz == 2u) ? K6_BIN_FLAG : 0u;
  u32 w0 = cid << 1; u32 w1 = w0 | 1u;
  scr[o_wblit + w0] = l1 | bf;
  scr[o_wnext + w0] = 0xFFFFFFFFu;
  u32 t0 = scr[o_wtail + l0];
  if (t0 >= (mc << 1)) { scr[o_whead + l0] = w0; } else { scr[o_wnext + t0] = w0; }
  scr[o_wtail + l0] = w0;
  scr[o_wblit + w1] = l0 | bf;
  scr[o_wnext + w1] = 0xFFFFFFFFu;
  u32 t1 = scr[o_wtail + l1];
  if (t1 >= (mc << 1)) { scr[o_whead + l1] = w1; } else { scr[o_wnext + t1] = w1; }
  scr[o_wtail + l1] = w1;
}

void kissat_def_kitten_assign(FullHdr *h, u32 lit, u32 rsn_cid) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 te = scr[FKH_TRL_END];
  if (mv < 256u || mv > 8192u || lit >= (mv << 1) || te >= mv) { return; }
  u32 v = lit >> 1;
  u32 o_rsn = 4224u + mv;
  u32 o_trl = 4224u + 5u * mv;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_vals = 4224u + 9u * mv;
  scr[o_vals + lit] = 1u; scr[o_vals + (lit ^ 1u)] = 2u;
  u32 lvl = scr[FKH_LVL];
  scr[4224u + v] = lvl;
  if (lvl == 0u && rsn_cid != 0xFFFFFFFFu) {
    u32 mc = mv << 2;
    u32 nc = scr[FKH_NC];
    if (rsn_cid < nc && nc < mc) {
      u32 o_cl_off = 4224u + 29u * mv;
      u32 o_cl_meta = 4224u + 33u * mv;
      u32 o_cl_aux = 4224u + 37u * mv;
      u32 o_units = 4224u + 41u * mv;
      u32 o_arena = 4224u + 47u * mv;
      u32 rsz = scr[o_cl_meta + rsn_cid] & 0xFFFFu;
      if (rsz > 1u) {
        u32 off = scr[FKH_ALEN]; u32 roff = scr[o_cl_off + rsn_cid];
        u32 acap = scr[FKH_ACAP]; u32 max_orig = mv << 1;
        if (off + 1u + rsz <= acap && roff + rsz <= acap) {
          u32 nant = 1u; u32 j = 0u; bool all_unit = true;
          while (j < rsz) {
            u32 ol = scr[o_arena + roff + j];
            if (ol != lit) {
              u32 ov = ol >> 1;
              if (ov < mv) {
                u32 orsn = scr[o_rsn + ov];
                if (nant < rsz && orsn < nc && (scr[o_cl_meta + orsn] & 0xFFFFu) == 1u) {
                  scr[o_arena + off + 1u + nant] = orsn; nant = nant + 1u;
                } else { all_unit = false; break; }
              } else { all_unit = false; break; }
            }
            j = j + 1u;
          }
          if (all_unit) {
            kissat_def_kitten_add_ticks(h, 1ULL);
            scr[o_arena + off] = lit;
            scr[o_arena + off + 1u] = rsn_cid;
            scr[FKH_ALEN] = off + 1u + nant;
            scr[o_cl_off + nc] = off;
            scr[o_cl_meta + nc] = 1u | KM_LRN;
            scr[o_cl_aux + nc] = nant;
            scr[FKH_NC] = nc + 1u;
            u32 nu = scr[FKH_NUNITS];
            if (nu < max_orig) { scr[o_units + nu] = nc; scr[FKH_NUNITS] = nu + 1u; }
            rsn_cid = nc;
          }
        }
      }
    }
  }
  scr[o_rsn + v] = rsn_cid;
  scr[o_trl + te] = lit; scr[FKH_TRL_END] = te + 1u;
  if (scr[FKH_UNASS] > 0u) { scr[FKH_UNASS] = scr[FKH_UNASS] - 1u; }
  u32 fl = scr[o_flags + v];
  scr[o_flags + v] = ((lit & 1u) != 0u) ? (fl | 1u) : (fl & (~1u));
}

void kissat_def_kitten_mtf(FullHdr *h, u32 v) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nv = scr[FKH_NV];
  if (mv < 256u || mv > 8192u || v >= nv || nv > mv) { return; }
  u32 o_qprev = 4224u + 2u * mv;
  u32 o_qnext = 4224u + 3u * mv;
  u32 o_qst = 4224u + 4u * mv;
  u32 ql = scr[FKH_QLAST];
  if (v == ql) { return; }
  u32 pv = scr[o_qprev + v]; u32 nx = scr[o_qnext + v];
  if (pv < nv) { scr[o_qnext + pv] = nx; } else { scr[FKH_QFIRST] = nx; }
  if (nx < nv) { scr[o_qprev + nx] = pv; } else { scr[FKH_QLAST] = pv; }
  u32 old_last = scr[FKH_QLAST];
  scr[o_qprev + v] = old_last; scr[o_qnext + v] = 0xFFFFFFFFu;
  if (old_last < nv) { scr[o_qnext + old_last] = v; } else { scr[FKH_QFIRST] = v; }
  scr[FKH_QLAST] = v;
  u32 st = scr[FKH_QSTAMP] + 1u;
  scr[FKH_QSTAMP] = st; scr[o_qst + v] = st;
}

void kissat_def_kitten_backtrack(FullHdr *h, u32 target_lvl) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nv = scr[FKH_NV];
  if (mv < 256u || mv > 8192u || nv > mv) { return; }
  u32 o_rsn = 4224u + mv;
  u32 o_qst = 4224u + 4u * mv;
  u32 o_trl = 4224u + 5u * mv;
  u32 o_vals = 4224u + 9u * mv;
  u32 te = scr[FKH_TRL_END];
  if (te > mv) { te = mv; }
  while (te > 0u) {
    u32 lit = scr[o_trl + te - 1u]; u32 v = lit >> 1;
    if (v >= nv || scr[4224u + v] <= target_lvl) { break; }
    te = te - 1u;
    scr[o_vals + lit] = 0u; scr[o_vals + (lit ^ 1u)] = 0u;
    scr[4224u + v] = 0u; scr[o_rsn + v] = 0xFFFFFFFFu;
    scr[FKH_UNASS] = scr[FKH_UNASS] + 1u;
    u32 qs = scr[FKH_QSEARCH];
    if (qs >= nv || scr[o_qst + v] > scr[o_qst + qs]) { scr[FKH_QSEARCH] = v; }
  }
  scr[FKH_TRL_END] = te; scr[FKH_LVL] = target_lvl;
  if (scr[FKH_PROP] > te) { scr[FKH_PROP] = te; }
}

u32 kissat_def_kitten_propagate(FullHdr *h) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nv = scr[FKH_NV]; u32 nc = scr[FKH_NC]; u32 acap = scr[FKH_ACAP];
  if (mv < 256u || mv > 8192u || nv > mv || nc > (mv << 2)) { return 0xFFFFFFFFu; }
  u32 mc = mv << 2;
  u32 o_trl = 4224u + 5u * mv;
  u32 o_vals = 4224u + 9u * mv;
  u32 o_whead = 4224u + 11u * mv;
  u32 o_wnext = 4224u + 13u * mv;
  u32 o_wblit = 4224u + 21u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_wtail = 4224u + 45u * mv;
  u32 o_arena = 4224u + 47u * mv;
  u64 ticks = 0ULL;
  while (scr[FKH_PROP] < scr[FKH_TRL_END] && scr[FKH_PROP] < mv) {
    u32 lit = scr[o_trl + scr[FKH_PROP]]; scr[FKH_PROP] = scr[FKH_PROP] + 1u;
    if (lit >= (nv << 1)) { continue; }
    u32 nl = lit ^ 1u; u64 visits = 0ULL; u32 prev = 0xFFFFFFFFu;
    u32 w = scr[o_whead + nl]; u32 wsteps = 0u;
    while (w < (nc << 1) && wsteps < (mc << 1)) {
      wsteps = wsteps + 1u;
      u32 nxt = scr[o_wnext + w]; visits = visits + 1ULL;
      u32 wb = scr[o_wblit + w]; u32 bv = wb & K6_LIT_MASK;
      if (bv >= (nv << 1)) { prev = w; w = nxt; continue; }
      u32 bvv = scr[o_vals + bv];
      if (bvv == 1u) { prev = w; w = nxt; continue; }
      u32 cid = w >> 1;
      if ((wb & K6_BIN_FLAG) != 0u) {
        if (bvv == 2u) {
          kissat_def_kitten_add_ticks(h, ticks + (visits >> 4) + 1ULL);
          return cid;
        }
        if (bvv == 0u) { kissat_def_kitten_assign(h, bv, cid); }
        prev = w; w = nxt; continue;
      }
      u32 off = scr[o_cl_off + cid];
      u32 sz = scr[o_cl_meta + cid] & 0xFFFFu;
      if (sz < 2u || off + sz > acap) { prev = w; w = nxt; continue; }
      u32 other = scr[o_arena + off] ^ scr[o_arena + off + 1u] ^ nl;
      if (other >= (nv << 1)) { prev = w; w = nxt; continue; }
      ticks = ticks + 1ULL;
      if (scr[o_vals + other] == 1u) {
        scr[o_wblit + w] = other; prev = w; w = nxt; continue;
      }
      u32 r = 2u; u32 ri = 0xFFFFFFFFu; u32 repl = 0u;
      while (r < sz) {
        u32 cand = scr[o_arena + off + r];
        if (cand < (nv << 1) && scr[o_vals + cand] != 2u) { ri = r; repl = cand; break; }
        r = r + 1u;
      }
      if (ri != 0xFFFFFFFFu) {
        scr[o_arena + off] = other; scr[o_arena + off + 1u] = repl; scr[o_arena + off + ri] = nl;
        if (prev >= (nc << 1)) { scr[o_whead + nl] = nxt; }
        else { scr[o_wnext + prev] = nxt; }
        if (scr[o_wtail + nl] == w) {
          scr[o_wtail + nl] = (prev >= (nc << 1)) ? 0xFFFFFFFFu : prev;
        }
        scr[o_wblit + w] = other;
        scr[o_wnext + w] = 0xFFFFFFFFu;
        u32 tr = scr[o_wtail + repl];
        if (tr >= (mc << 1)) { scr[o_whead + repl] = w; }
        else { scr[o_wnext + tr] = w; }
        scr[o_wtail + repl] = w;
        w = nxt; continue;
      }
      scr[o_wblit + w] = other; prev = w; w = nxt;
      u32 ov = scr[o_vals + other];
      if (ov == 2u) {
        kissat_def_kitten_add_ticks(h, ticks + (visits >> 4) + 1ULL);
        return cid;
      }
      if (ov == 0u) { kissat_def_kitten_assign(h, other, cid); }
    }
    ticks = ticks + (visits >> 4) + 1ULL;
  }
  kissat_def_kitten_add_ticks(h, ticks);
  return 0xFFFFFFFFu;
}

void kissat_def_kitten_analyze_clause(FullHdr *h, u32 cid, u32 skip_v) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nc = scr[FKH_NC]; u32 nv = scr[FKH_NV]; u32 acap = scr[FKH_ACAP];
  if (mv < 256u || mv > 8192u || cid >= nc || nc > (mv << 2) || nv > mv) { return; }
  u32 max_orig = mv << 1;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_ana = 4224u + 7u * mv;
  u32 o_kl = 4224u + 8u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_res = 4224u + 43u * mv;
  u32 o_arena = 4224u + 47u * mv;
  u32 clvl = scr[FKH_LVL]; u32 off = scr[o_cl_off + cid];
  u32 sz = scr[o_cl_meta + cid] & 0xFFFFu;
  if (off + sz > acap) { return; }
  if (scr[FKH_NRES] < max_orig) {
    scr[o_res + scr[FKH_NRES]] = cid; scr[FKH_NRES] = scr[FKH_NRES] + 1u;
  } else { scr[FKH_NRES] = max_orig + 1u; }
  u32 i = 0u;
  while (i < sz) {
    u32 l = scr[o_arena + off + i]; u32 v = l >> 1;
    if (v < nv && v != skip_v && (scr[o_flags + v] & 2u) == 0u) {
      scr[o_flags + v] = scr[o_flags + v] | 2u;
      if (scr[FKH_NANA] < mv) {
        scr[o_ana + scr[FKH_NANA]] = v; scr[FKH_NANA] = scr[FKH_NANA] + 1u;
      }
      u32 vlvl = scr[4224u + v];
      if (vlvl == clvl) {
        scr[FKH_OPEN] = scr[FKH_OPEN] + 1u;
      } else if (scr[FKH_NKL] < mv) {
        scr[o_kl + scr[FKH_NKL]] = l; scr[FKH_NKL] = scr[FKH_NKL] + 1u;
      } else { scr[FKH_NKL] = mv + 1u; }
    }
    i = i + 1u;
  }
}

bool kissat_def_kitten_analyze(FullHdr *h, u32 confl_cid) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nv = scr[FKH_NV];
  if (mv < 256u || mv > 8192u || nv > mv) { return false; }
  u32 mc = mv << 2; u32 max_orig = mv << 1;
  u32 o_rsn = 4224u + mv;
  u32 o_trl = 4224u + 5u * mv;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_ana = 4224u + 7u * mv;
  u32 o_kl = 4224u + 8u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_cl_aux = 4224u + 37u * mv;
  u32 o_res = 4224u + 43u * mv;
  u32 o_arena = 4224u + 47u * mv;
  scr[FKH_NKL] = 1u; scr[FKH_NANA] = 0u; scr[FKH_NRES] = 0u; scr[FKH_OPEN] = 0u;
  kissat_def_kitten_analyze_clause(h, confl_cid, 0xFFFFFFFFu);
  u32 clvl = scr[FKH_LVL]; u32 idx = scr[FKH_TRL_END];
  if (idx > mv) { idx = mv; }
  u32 uip = 0xFFFFFFFFu;
  while (scr[FKH_OPEN] > 0u) {
    if (idx == 0u) { break; }
    idx = idx - 1u;
    u32 p = scr[o_trl + idx]; u32 pv = p >> 1;
    if (pv < nv && (scr[o_flags + pv] & 2u) != 0u && scr[4224u + pv] == clvl) {
      scr[FKH_OPEN] = scr[FKH_OPEN] - 1u;
      if (scr[FKH_OPEN] == 0u) { uip = p ^ 1u; break; }
      u32 rsn = scr[o_rsn + pv];
      if (rsn == 0xFFFFFFFFu) { uip = p ^ 1u; break; }
      kissat_def_kitten_analyze_clause(h, rsn, pv);
    }
  }
  u32 nana = scr[FKH_NANA]; if (nana > mv) { nana = mv; }
  u32 ai = 0u;
  while (ai < nana) {
    u32 av = scr[o_ana + ai];
    if (av < nv) { scr[o_flags + av] = scr[o_flags + av] & (~2u); }
    ai = ai + 1u;
  }
  u32 nres = scr[FKH_NRES]; u32 nkl = scr[FKH_NKL];
  if (uip == 0xFFFFFFFFu || uip >= (nv << 1) ||
      nres > max_orig || nkl == 0u || nkl > mv) {
    return false;
  }
  scr[o_kl] = uip;
  u32 jlvl = 0u; u32 i = 1u;
  while (i < nkl) {
    u32 kl_l = scr[o_kl + i];
    u32 kv = kl_l >> 1;
    if (kv < nv) {
      u32 il = scr[4224u + kv];
      if (il > jlvl) {
        jlvl = il;
        if (i > 1u) {
          scr[o_kl + i] = scr[o_kl + 1u];
          scr[o_kl + 1u] = kl_l;
        }
      }
    }
    i = i + 1u;
  }
  ai = 0u; while (ai < nana) { kissat_def_kitten_mtf(h, scr[o_ana + ai]); ai = ai + 1u; }
  u32 nc = scr[FKH_NC]; u32 off = scr[FKH_ALEN];
  if (nc >= mc || off + nkl + nres > scr[FKH_ACAP]) { return false; }
  kissat_def_kitten_add_ticks(h, 1ULL);
  i = 0u; while (i < nkl) { scr[o_arena + off + i] = scr[o_kl + i]; i = i + 1u; }
  i = 0u; while (i < nres) { scr[o_arena + off + nkl + i] = scr[o_res + i]; i = i + 1u; }
  scr[FKH_ALEN] = off + nkl + nres;
  scr[o_cl_off + nc] = off;
  scr[o_cl_meta + nc] = nkl | KM_LRN; scr[o_cl_aux + nc] = nres;
  scr[FKH_NC] = nc + 1u;
  if (nkl == 1u) {
    u32 o_units = 4224u + 41u * mv;
    u32 nu = scr[FKH_NUNITS];
    if (nu < max_orig) { scr[o_units + nu] = nc; scr[FKH_NUNITS] = nu + 1u; }
  } else {
    kissat_def_kitten_watch(h, nc, scr[o_kl], scr[o_kl + 1u], nkl);
  }
  kissat_def_kitten_backtrack(h, jlvl);
  kissat_def_kitten_assign(h, uip, nc);
  return true;
}

u64 kissat_def_kitten_solve(FullHdr *h, u32 tick_lim) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  if (mv < 256u || mv > 8192u) { return 0ULL; }
  kissat_def_kitten_backtrack(h, 0u);
  if (scr[FKH_INCONS] != 0xFFFFFFFFu) { return 20ULL; }
  scr[FKH_TICK_LIM] = tick_lim; scr[FKH_TICKS] = 0u;
  u32 nv = scr[FKH_NV]; u32 nc = scr[FKH_NC];
  u32 acap = scr[FKH_ACAP]; u32 nunits = scr[FKH_NUNITS];
  u32 mc = mv << 2; u32 max_orig = mv << 1;
  if (nv > mv || nc > mc || nunits > max_orig) { return 0ULL; }
  u32 o_qprev = 4224u + 2u * mv;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_vals = 4224u + 9u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_units = 4224u + 41u * mv;
  u32 o_arena = 4224u + 47u * mv;
  u32 ui = 0u;
  while (ui < nunits) {
    u32 ucid = scr[o_units + ui];
    if (ucid < nc) {
      u32 off = scr[o_cl_off + ucid];
      if (off < acap) {
        u32 ul = scr[o_arena + off];
        if (ul < (nv << 1)) {
          u32 uv = scr[o_vals + ul];
          if (uv == 2u) { scr[FKH_INCONS] = ucid; return 20ULL; }
          if (uv == 0u) { kissat_def_kitten_assign(h, ul, ucid); }
        }
      }
    }
    ui = ui + 1u;
  }
  u32 confl = kissat_def_kitten_propagate(h);
  if (confl != 0xFFFFFFFFu) { scr[FKH_INCONS] = confl; return 20ULL; }
  while (h->fuel > 0ULL) {
    h->fuel = h->fuel - 1ULL;
    if (confl != 0xFFFFFFFFu) {
      if (scr[FKH_LVL] == 0u) { scr[FKH_INCONS] = confl; return 20ULL; }
      if (!kissat_def_kitten_analyze(h, confl)) { return 0ULL; }
      confl = kissat_def_kitten_propagate(h);
      continue;
    }
    if (scr[FKH_UNASS] == 0u) { return 10ULL; }
    if (scr[FKH_TICKS] >= scr[FKH_TICK_LIM]) { return 0ULL; }
    u32 cur = scr[FKH_QSEARCH]; u32 pick = 0xFFFFFFFFu; u32 steps = 0u;
    while (cur < nv && steps < nv) {
      if (scr[o_vals + (cur << 1)] == 0u) { pick = cur; break; }
      cur = scr[o_qprev + cur]; steps = steps + 1u;
    }
    if (pick == 0xFFFFFFFFu) {
      cur = scr[FKH_QLAST]; steps = 0u;
      while (cur < nv && steps < nv) {
        if (scr[o_vals + (cur << 1)] == 0u) { pick = cur; break; }
        cur = scr[o_qprev + cur]; steps = steps + 1u;
      }
    }
    if (pick == 0xFFFFFFFFu) {
      cur = 0u;
      while (cur < nv) {
        if (scr[o_vals + (cur << 1)] == 0u) { pick = cur; break; }
        cur = cur + 1u;
      }
    }
    if (pick == 0xFFFFFFFFu) { return 10ULL; }
    scr[FKH_QSEARCH] = pick;
    u32 ph = (scr[o_flags + pick] ^ scr[FKH_PHASE]) & 1u;
    scr[FKH_LVL] = scr[FKH_LVL] + 1u;
    kissat_def_kitten_assign(h, (pick << 1) | ph, 0xFFFFFFFFu);
    confl = kissat_def_kitten_propagate(h);
  }
  return 0ULL;
}

void kissat_def_kitten_core(FullHdr *h) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nc = scr[FKH_NC]; u32 nv = scr[FKH_NV]; u32 acap = scr[FKH_ACAP];
  if (mv < 256u || mv > 8192u || nc > (mv << 2) || nv > mv) { return; }
  u32 o_rsn = 4224u + mv;
  u32 o_trl = 4224u + 5u * mv;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_cl_aux = 4224u + 37u * mv;
  u32 o_arena = 4224u + 47u * mv;
  u32 i = 0u;
  while (i < nc) { scr[o_cl_meta + i] = scr[o_cl_meta + i] & (~KM_CORE); i = i + 1u; }
  u32 inc = scr[FKH_INCONS];
  if (inc < nc) {
    i = 0u; while (i < nv) { scr[o_flags + i] = scr[o_flags + i] & (~2u); i = i + 1u; }
    scr[o_cl_meta + inc] = scr[o_cl_meta + inc] | KM_CORE;
    u32 off = scr[o_cl_off + inc]; u32 sz = scr[o_cl_meta + inc] & 0xFFFFu;
    if (off + sz <= acap) {
      u32 j = 0u;
      while (j < sz) {
        u32 lv = scr[o_arena + off + j] >> 1;
        if (lv < nv) { scr[o_flags + lv] = scr[o_flags + lv] | 2u; }
        j = j + 1u;
      }
    }
    u32 ti = scr[FKH_TRL_END]; if (ti > mv) { ti = mv; }
    while (ti > 0u) {
      ti = ti - 1u;
      u32 v = scr[o_trl + ti] >> 1;
      if (v >= nv || (scr[o_flags + v] & 2u) == 0u) { continue; }
      scr[o_flags + v] = scr[o_flags + v] & (~2u);
      u32 rsn = scr[o_rsn + v];
      if (rsn >= nc) { continue; }
      scr[o_cl_meta + rsn] = scr[o_cl_meta + rsn] | KM_CORE;
      u32 roff = scr[o_cl_off + rsn]; u32 rsz = scr[o_cl_meta + rsn] & 0xFFFFu;
      if (roff + rsz <= acap) {
        u32 j = 0u;
        while (j < rsz) {
          u32 lv = scr[o_arena + roff + j] >> 1;
          if (lv < nv && lv != v) { scr[o_flags + lv] = scr[o_flags + lv] | 2u; }
          j = j + 1u;
        }
      }
    }
    i = 0u; while (i < nv) { scr[o_flags + i] = scr[o_flags + i] & (~2u); i = i + 1u; }
  }
  u32 pass = 0u; bool changed = true;
  while (changed && pass < nc) {
    changed = false; pass = pass + 1u;
    u32 cid = nc;
    while (cid > 0u) {
      cid = cid - 1u;
      u32 meta = scr[o_cl_meta + cid];
      if ((meta & KM_CORE) != 0u) {
        u32 off = scr[o_cl_off + cid]; u32 sz = meta & 0xFFFFu;
        if ((meta & KM_LRN) != 0u) {
          u32 na = scr[o_cl_aux + cid];
          if (off + sz + na <= acap) {
            u32 j = 0u;
            while (j < na) {
              u32 ant = scr[o_arena + off + sz + j];
              if (ant < nc && (scr[o_cl_meta + ant] & KM_CORE) == 0u) {
                scr[o_cl_meta + ant] = scr[o_cl_meta + ant] | KM_CORE; changed = true;
              }
              j = j + 1u;
            }
          }
        }
      }
    }
  }
}

u32 kissat_def_pick_random(FullHdr *h, u32 r) {
  if (r == 0u) { return 0u; }
  u32 *scr = (u32 *)h->scratch_buf;
  u64 rng = ((u64)scr[FKH_GEN_HI] << 32) | (u64)scr[FKH_GEN_LO];
  rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
  scr[FKH_GEN_LO] = (u32)rng;
  scr[FKH_GEN_HI] = (u32)(rng >> 32);
  u32 tmp = (u32)(rng >> 32);
  return (u32)(((u64)r * (u64)tmp) >> 32);
}

bool kissat_def_kitten_shrink_and_shuffle(FullHdr *h, u32 tick_lim) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 mv = scr[FKH_MAX_V];
  u32 nv = scr[FKH_NV];
  u32 onc = scr[FKH_ORIG_NC];
  u32 acap = scr[FKH_ACAP];
  if (mv < 256u || mv > 8192u || nv == 0u || nv > mv || onc > (mv << 2)) { return false; }
  u32 mc = mv << 2;
  u32 o_qprev = 4224u + 2u * mv;
  u32 o_qnext = 4224u + 3u * mv;
  u32 o_qst = 4224u + 4u * mv;
  u32 o_vals = 4224u + 9u * mv;
  u32 o_whead = 4224u + 11u * mv;
  u32 o_wnext = 4224u + 13u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_cl_aux = 4224u + 37u * mv;
  u32 o_units = 4224u + 41u * mv;
  u32 o_wtail = 4224u + 45u * mv;
  u32 o_arena = 4224u + 47u * mv;

  scr[FKH_LVL] = 0u;
  scr[FKH_PROP] = 0u;
  scr[FKH_TRL_END] = 0u;
  scr[FKH_UNASS] = nv;
  scr[FKH_QSEARCH] = scr[FKH_QLAST];
  scr[FKH_INCONS] = 0xFFFFFFFFu;
  u32 vi = 0u;
  while (vi < nv) {
    scr[4224u + vi] = 0u;
    scr[4224u + mv + vi] = 0xFFFFFFFFu;
    vi = vi + 1u;
  }
  u32 i = 0u;
  while (i < (nv << 1)) {
    scr[o_vals + i] = 0u;
    scr[o_whead + i] = 0xFFFFFFFFu;
    scr[o_wtail + i] = 0xFFFFFFFFu;
    i = i + 1u;
  }
  u32 new_nc = 0u;
  u32 dst_off = 0u;
  u32 nunits = 0u;
  u32 cid = 0u;
  while (cid < onc) {
    u32 meta = scr[o_cl_meta + cid];
    if ((meta & KM_CORE_FID) != 0u) {
      u32 sz = meta & 0xFFFFu;
      u32 src_off = scr[o_cl_off + cid];
      u32 aux = scr[o_cl_aux + cid];
      if (src_off + sz > acap || dst_off + sz > acap) { return false; }
      if (dst_off != src_off) {
        u32 m = 0u;
        while (m < sz) {
          scr[o_arena + dst_off + m] = scr[o_arena + src_off + m];
          m = m + 1u;
        }
      }
      scr[o_cl_off + new_nc] = dst_off;
      scr[o_cl_meta + new_nc] = sz;
      scr[o_cl_aux + new_nc] = aux;
      if (sz == 0u) {
        if (scr[FKH_INCONS] == 0xFFFFFFFFu) { scr[FKH_INCONS] = new_nc; }
      } else if (sz == 1u) {
        scr[o_units + nunits] = new_nc;
        nunits = nunits + 1u;
      } else {
        kissat_def_kitten_watch(h, new_nc, scr[o_arena + dst_off], scr[o_arena + dst_off + 1u], sz);
      }
      new_nc = new_nc + 1u;
      dst_off = dst_off + sz;
    }
    cid = cid + 1u;
  }
  scr[FKH_NC] = new_nc;
  scr[FKH_ORIG_NC] = new_nc;
  scr[FKH_ALEN] = dst_off;
  scr[FKH_NUNITS] = nunits;
  if (new_nc < 2u) { return false; }

  u32 qs = 0u;
  while (qs < nv) {
    u32 idx = kissat_def_pick_random(h, nv);
    u32 pv = scr[o_qprev + idx];
    u32 nx = scr[o_qnext + idx];
    if (pv < nv) { scr[o_qnext + pv] = nx; } else { scr[FKH_QFIRST] = nx; }
    if (nx < nv) { scr[o_qprev + nx] = pv; } else { scr[FKH_QLAST] = pv; }
    u32 ol = scr[FKH_QLAST];
    scr[o_qprev + idx] = ol;
    scr[o_qnext + idx] = 0xFFFFFFFFu;
    if (ol < nv) { scr[o_qnext + ol] = idx; } else { scr[FKH_QFIRST] = idx; }
    scr[FKH_QLAST] = idx;
    u32 qst = scr[FKH_QSTAMP] + 1u;
    scr[FKH_QSTAMP] = qst;
    scr[o_qst + idx] = qst;
    qs = qs + 1u;
  }
  scr[FKH_QSEARCH] = scr[FKH_QLAST];

  u32 nl = nv << 1;
  u32 lit = 0u;
  while (lit < nl) {
    u32 w = scr[o_whead + lit];
    u32 cnt = 0u;
    while (w < (mc << 1) && dst_off + cnt < acap) {
      scr[o_arena + dst_off + cnt] = w;
      cnt = cnt + 1u;
      w = scr[o_wnext + w];
    }
    if (cnt > 1u) {
      u32 k = 0u;
      while (k < cnt) {
        // -- suspected bug: (upstream kitten.c:765 C09) pick_random(h, k) < k gives Sattolo
        // derangement bias (j == k impossible) instead of Fisher-Yates [0..k].
        u32 j = kissat_def_pick_random(h, k);
        if (j != k) {
          u32 t = scr[o_arena + dst_off + k];
          scr[o_arena + dst_off + k] = scr[o_arena + dst_off + j];
          scr[o_arena + dst_off + j] = t;
        }
        k = k + 1u;
      }
      u32 first_w = scr[o_arena + dst_off];
      scr[o_whead + lit] = first_w;
      u32 prev_w = first_w;
      k = 1u;
      while (k < cnt) {
        u32 cur_w = scr[o_arena + dst_off + k];
        scr[o_wnext + prev_w] = cur_w;
        prev_w = cur_w;
        k = k + 1u;
      }
      scr[o_wnext + prev_w] = 0xFFFFFFFFu;
      scr[o_wtail + lit] = prev_w;
    }
    lit = lit + 1u;
  }

  u32 ui = 0u;
  while (ui < nunits) {
    // -- suspected bug: (upstream kitten.c:783 C09) pick_random(h, ui) < ui gives Sattolo
    // derangement bias (j == ui impossible) instead of Fisher-Yates [0..ui].
    u32 j = kissat_def_pick_random(h, ui);
    if (j != ui) {
      u32 t = scr[o_units + ui];
      scr[o_units + ui] = scr[o_units + j];
      scr[o_units + j] = t;
    }
    ui = ui + 1u;
  }

  if (kissat_def_kitten_solve(h, tick_lim) != 20ULL) { return false; }
  kissat_def_kitten_core(h);
  u32 z = 0u;
  while (z < 128u) { scr[M8_POS_MASK + z] = 0u; z = z + 1u; }
  bool any = false;
  u32 onc2 = scr[FKH_ORIG_NC];
  i = 0u;
  while (i < onc2) {
    if ((scr[o_cl_meta + i] & KM_CORE_FID) != 0u) {
      u32 eid = scr[o_cl_aux + i];
      u32 idx = eid & 0x7FFu;
      u32 mbase = ((eid >> 11) == 0u) ? M8_POS_MASK : M8_NEG_MASK;
      u32 widx = mbase + (idx >> 5);
      scr[widx] = scr[widx] | (1u << (idx & 31u));
      any = true;
    }
    i = i + 1u;
  }
  if (any) { scr[M8_GF_IDX] = 1u; scr[M8_RG_IDX] = 1u; }
  return any;
}

u64 kissat_def_kitten_extract_and_solve(
    FullHdr *h, u32 v, u32 np, u32 nn, u32 mode, u32 tick_lim) {
  bool flip_sides = (mode & 1u) != 0u;
  bool second_pass = (mode & 2u) != 0u;
  u32 mv = (u32)kissat_def_kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return 0ULL; }
  u32 mc = mv << 2; u32 max_orig = mv << 1;
  u32 o_rsn = 4224u + mv;
  u32 o_qprev = 4224u + 2u * mv;
  u32 o_qnext = 4224u + 3u * mv;
  u32 o_qst = 4224u + 4u * mv;
  u32 o_flags = 4224u + 6u * mv;
  u32 o_vals = 4224u + 9u * mv;
  u32 o_whead = 4224u + 11u * mv;
  u32 o_cl_off = 4224u + 29u * mv;
  u32 o_cl_meta = 4224u + 33u * mv;
  u32 o_cl_aux = 4224u + 37u * mv;
  u32 o_units = 4224u + 41u * mv;
  u32 o_wtail = 4224u + 45u * mv;
  u32 o_arena = 4224u + 47u * mv;
  u32 *scr = (u32 *)h->scratch_buf;
  u32 *ar = (u32 *)h->arena;
  u32 *tmk = (u32 *)h->tarjan_mark;
  u32 *exp = (u32 *)h->wsort;
  u32 *tmp = (u32 *)h->tmp_lits;
  u32 acap = (u32)(h->scratch_cap - (u64)o_arena);
  u32 max_csz = (h->max_vars < 65535ULL) ? (u32)h->max_vars : 65535u;
  u32 nv = 0u; u32 nc = 0u; u32 alen = 0u; u32 nunits = 0u;
  u32 trivial_eid = 0xFFFFFFFFu; bool abort_def = false;
  u32 pl = v << 1; u32 nl = pl | 1u;
  u32 s_step = 0u;
  while (s_step < 2u && !abort_def && trivial_eid == 0xFFFFFFFFu) {
    u32 side = flip_sides ? (1u - s_step) : s_step;
    u32 cnt = (side == 0u) ? np : nn;
    u32 off_s = (side == 0u) ? 0u : M8_NEG_OFF;
    u32 mb = (side == 0u) ? M8_POS_MASK : M8_NEG_MASK;
    u32 except = (side == 0u) ? pl : nl;
    u32 step = 0u;
    while (step < cnt && !abort_def) {
      u32 idx = second_pass ? (cnt - 1u - step) : step;
      step = step + 1u;
      if (second_pass && ((scr[mb + (idx >> 5)] >> (idx & 31u)) & 1u) == 0u) { continue; }
      u32 w = scr[off_s + idx];
      u32 eid = (side << 11) | idx;
      if ((w & PW_BIN_FLAG) != 0u) {
        u32 l = w & PW_LIT_MASK;
        u32 lv = l >> 1;
        if (tmk[lv] == 0u) {
          if (nv >= mv || (u64)nv >= (h->cur_vars << 1)) { abort_def = true; break; }
          exp[nv] = lv; nv = nv + 1u; tmk[lv] = nv;
        }
        if (nc >= max_orig || alen + 1u > acap) { abort_def = true; break; }
        scr[o_arena + alen] = ((tmk[lv] - 1u) << 1) | (l & 1u);
        scr[o_cl_off + nc] = alen; scr[o_cl_meta + nc] = 1u; scr[o_cl_aux + nc] = eid;
        scr[o_units + nunits] = nc; nunits = nunits + 1u; nc = nc + 1u; alen = alen + 1u;
      } else {
        u32 sz = ar[(u64)w + 2ULL];
        u32 csz = 0u; u32 m = 0u;
        while (m < sz) {
          u32 l = ar[(u64)w + 3ULL + (u64)m];
          if (l != except) {
            u32 lv = l >> 1;
            if (tmk[lv] == 0u) {
              if (nv >= mv || (u64)nv >= (h->cur_vars << 1)) { abort_def = true; break; }
              exp[nv] = lv; nv = nv + 1u; tmk[lv] = nv;
            }
            if (csz >= max_csz) { abort_def = true; break; }
            tmp[csz] = ((tmk[lv] - 1u) << 1) | (l & 1u); csz = csz + 1u;
          }
          m = m + 1u;
        }
        if (abort_def) { break; }
        if (csz == 0u) { trivial_eid = eid; break; }
        if (nc >= max_orig || alen + csz > acap) { abort_def = true; break; }
        m = 0u; while (m < csz) { scr[o_arena + alen + m] = tmp[m]; m = m + 1u; }
        scr[o_cl_off + nc] = alen; scr[o_cl_meta + nc] = csz;
        scr[o_cl_aux + nc] = eid;
        if (csz == 1u) { scr[o_units + nunits] = nc; nunits = nunits + 1u; }
        nc = nc + 1u; alen = alen + csz;
      }
    }
    s_step = s_step + 1u;
  }
  u32 ci = 0u;
  while (ci < nv) { tmk[exp[ci]] = 0u; ci = ci + 1u; }
  // -- local bugfix: (cyber-v2 P1 C07+C08) return 2ULL on trivial core to skip shrink/shuffle.
  if (trivial_eid != 0xFFFFFFFFu) {
    u32 idx = trivial_eid & 0x7FFu;
    u32 mbase = ((trivial_eid >> 11) == 0u) ? M8_POS_MASK : M8_NEG_MASK;
    u32 z = 0u; while (z < 128u) { scr[M8_POS_MASK + z] = 0u; z = z + 1u; }
    scr[mbase + (idx >> 5)] = 1u << (idx & 31u);
    scr[M8_GF_IDX] = 1u; scr[M8_RG_IDX] = 1u;
    return 2ULL;
  }
  if (abort_def || nv == 0u || nc < 2u) { return 0ULL; }
  scr[FKH_NV] = nv; scr[FKH_NC] = nc; scr[FKH_ORIG_NC] = nc;
  scr[FKH_LVL] = 0u; scr[FKH_PROP] = 0u; scr[FKH_TRL_END] = 0u; scr[FKH_UNASS] = nv;
  scr[FKH_INCONS] = 0xFFFFFFFFu;
  scr[FKH_QFIRST] = 0u; scr[FKH_QLAST] = nv - 1u;
  scr[FKH_QSEARCH] = nv - 1u; scr[FKH_QSTAMP] = nv;
  scr[FKH_TICKS] = 0u; scr[FKH_TICK_LIM] = tick_lim;
  scr[FKH_ALEN] = alen; scr[FKH_ACAP] = acap;
  scr[FKH_NANA] = 0u; scr[FKH_NKL] = 0u; scr[FKH_NRES] = 0u; scr[FKH_NUNITS] = nunits;
  scr[FKH_OPEN] = 0u; scr[FKH_PHASE] = 0u;
  scr[FKH_MAX_V] = mv; scr[FKH_MAX_CL] = mc; scr[FKH_MAX_ORIG] = max_orig;
  u32 i = 0u;
  while (i < nv) {
    scr[4224u + i] = 0u; scr[o_rsn + i] = 0xFFFFFFFFu; scr[o_flags + i] = 0u;
    scr[o_qst + i] = i + 1u;
    scr[o_qprev + i] = (i == 0u) ? 0xFFFFFFFFu : (i - 1u);
    scr[o_qnext + i] = (i + 1u >= nv) ? 0xFFFFFFFFu : (i + 1u);
    i = i + 1u;
  }
  i = 0u;
  while (i < (nv << 1)) {
    scr[o_vals + i] = 0u; scr[o_whead + i] = 0xFFFFFFFFu; scr[o_wtail + i] = 0xFFFFFFFFu;
    i = i + 1u;
  }
  i = 0u;
  while (i < nc) {
    u32 sz = scr[o_cl_meta + i] & 0xFFFFu;
    if (sz >= 2u) {
      u32 off = scr[o_cl_off + i];
      kissat_def_kitten_watch(h, i, scr[o_arena + off], scr[o_arena + off + 1u], sz);
    }
    i = i + 1u;
  }
  if (kissat_def_kitten_solve(h, tick_lim) != 20ULL) { return 0ULL; }
  kissat_def_kitten_core(h);
  u32 z = 0u; while (z < 128u) { scr[M8_POS_MASK + z] = 0u; z = z + 1u; }
  bool any = false; u32 onc = scr[FKH_ORIG_NC]; i = 0u;
  while (i < onc) {
    if ((scr[o_cl_meta + i] & KM_CORE_FID) != 0u) {
      u32 eid = scr[o_cl_aux + i];
      u32 idx = eid & 0x7FFu;
      u32 mbase = ((eid >> 11) == 0u) ? M8_POS_MASK : M8_NEG_MASK;
      u32 widx = mbase + (idx >> 5);
      scr[widx] = scr[widx] | (1u << (idx & 31u));
      any = true;
    }
    i = i + 1u;
  }
  if (any) { scr[M8_GF_IDX] = 1u; scr[M8_RG_IDX] = 1u; }
  return any ? 1ULL : 0ULL;
}

void kissat_find_definition_dir(FullHdr *h, u32 v, u32 np, u32 nn, bool swap) {
  u32 mv = (u32)kissat_def_kitten_max_vars(h->scratch_cap);
  if (mv == 0u) { return; }
  u32 *scr = (u32 *)h->scratch_buf;
  u32 gen_init = scr[FKH_INIT_CNT];
  scr[FKH_INIT_CNT] = gen_init + 1u;
  scr[FKH_GEN_LO] = gen_init;
  scr[FKH_GEN_HI] = 0u;
  if (np == 0u || nn == 0u || np + nn > (mv << 1)) { return; }
  u32 m1 = swap ? 1u : 0u;
  u64 ext_st = kissat_def_kitten_extract_and_solve(h, v, np, nn, m1, FID_K6_TICK_P1);
  if (ext_st == 0ULL) { return; }
  if (ext_st == 1ULL && !kissat_def_kitten_shrink_and_shuffle(h, FID_K6_TICK_P2)) {
    scr[M8_GF_IDX] = 0u; scr[M8_RG_IDX] = 0u;
    return;
  }
  bool has_pos = false; bool has_neg = false; u32 mi = 0u;
  while (mi < 64u) {
    if (scr[M8_POS_MASK + mi] != 0u) { has_pos = true; }
    if (scr[M8_NEG_MASK + mi] != 0u) { has_neg = true; }
    mi = mi + 1u;
  }
  u32 pl = v << 1; u32 nl = pl | 1u;
  i8 *vals = (i8 *)h->values;
  if (!has_pos && has_neg) {
    i8 uv = vals[nl];
    if (uv < (i8)0) { h->inconsistent = 1ULL; }
    else if (uv == (i8)0) { kissat_assign_at_level(h, nl, 0xFFFFFFFFu, 0u); }
  } else if (has_pos && !has_neg) {
    i8 uv = vals[pl];
    if (uv < (i8)0) { h->inconsistent = 1ULL; }
    else if (uv == (i8)0) { kissat_assign_at_level(h, pl, 0xFFFFFFFFu, 0u); }
  }
}

void kissat_find_gates_dir(FullHdr *h, u32 v, u32 np, u32 nn, bool swap) {
  u32 *scr = (u32 *)h->scratch_buf;
  u32 k = 0u;
  while (k < 130u) { scr[M8_POS_MASK + k] = 0u; k = k + 1u; }
  if (np == 0u || nn == 0u) { return; }
  if (kissat_find_equivalence_gate_dir(h, np, nn, swap)) { return; }
  u32 pl = v << 1; u32 nl = pl | 1u;
  if (swap) {
    if (kissat_find_and_gate(h, pl, np, nn)) { return; }
    if (kissat_find_and_gate(h, nl, nn, np)) { return; }
    if (kissat_find_ite_gate_side(h, v, np, nn, true)) { return; }
    if (kissat_find_ite_gate_side(h, v, np, nn, false)) { return; }
  } else {
    if (kissat_find_and_gate(h, nl, nn, np)) { return; }
    if (kissat_find_and_gate(h, pl, np, nn)) { return; }
    if (kissat_find_ite_gate_side(h, v, np, nn, false)) { return; }
    if (kissat_find_ite_gate_side(h, v, np, nn, true)) { return; }
  }
  kissat_find_definition_dir(h, v, np, nn, swap);
}

"

end

end LeanQbe.T.Examples.Kissat.Src.Definition
