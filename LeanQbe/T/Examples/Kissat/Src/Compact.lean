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
# Kissat C0 Variable Compaction & Remapping (`Src/Compact.lean`)

Mirrors upstream `kissat/src/compact.c` (`13` live functions, DAG level `L3`):
- `kissat_compacting` (R4: `kissat_compacting`)
- `kissat_compact_flush_trail` (R4: `kissat_compact_flush_trail`)
- `kissat_compact_mark_live` (R4: `kissat_compact_mark_live`)
- `kissat_compact_assign_map` (R4: `kissat_compact_assign_map`)
- `kissat_compact_record_extend` (R4: `kissat_compact_record_extend`)
- `kissat_compact_binaries` (R4: `kissat_compact_binaries`)
- `kissat_compact_arena` (R4: `kissat_compact_arena`)
- `kissat_compact_variables` (R4: `kissat_compact_variables`)
- `kissat_compact_queue_sift` (R4: `kissat_compact_queue_sift`)
- `kissat_compact_queue` (R4: `kissat_compact_queue`)
- `kissat_compact_heap_sift` (R4: `kissat_compact_heap_sift`)
- `kissat_compact_heap` (R4: `kissat_compact_heap`)
- `kissat_compact` (R4: `kissat_compact`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! compact "#include \"kissat_internal.h\"

extern u64 f64u_mul(u64 a, u64 b);
extern u64 f64u_div(u64 a, u64 b);
extern u64 f64u_from_u64(u64 x);
extern u64 f64u_to_u64(u64 a);
extern u32 kissat_arena_next(FullHdr *h, u32 cref);
extern void kissat_defrag_vectors(FullHdr *h);
extern bool kissat_push_watch(FullHdr *h, u32 lit, u32 w0, u32 w1, u32 cnt);
extern void kissat_push_heap(FullHdr *h, u32 v);
extern u64 kissat_flush_trail(FullHdr *h);
extern bool kissat_rewatch_arena(FullHdr *h, u64 dst);
extern void kissat_mark_reason_clauses_impl(FullHdr *h, bool set_flag);

bool kissat_compacting(FullHdr *h) {
  if (h->dense_mode != 0ULL) { return false; }
  u64 cv = h->cur_vars;
  u32 *fl = (u32 *)h->flags;
  u64 act = 0ULL;
  u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & FL_ACTIVE) != 0u) { act = act + 1ULL; }
    v = v + 1ULL;
  }
  u64 inactive = cv - act;
  u64 limit = f64u_to_u64(f64u_mul(f64u_div(0x4024000000000000ULL, 0x4059000000000000ULL),
      f64u_from_u64(cv)));
  return (inactive > limit);
}

u64 kissat_compact_flush_trail(FullHdr *h) {
  if (h->inconsistent != 0ULL || h->unflushed > 0ULL ||
      h->propagated < h->trail_end ||
      (h->cur_level == 0ULL && h->trail_end > 0ULL)) {
    return kissat_flush_trail(h);
  }
  return 1ULL;
}

void kissat_compact_mark_live(FullHdr *h) {
  u64 cv = h->cur_vars;
  u64 nlits = cv << 1;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *map = (u32 *)h->work_stk1;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u32 *ar = (u32 *)h->arena;
  u64 v = 0ULL;
  while (v < cv) {
    map[v] = ((fl[v] & FL_ACTIVE) != 0u && vals[v << 1] == (i8)0) ? 1u : 0u;
    v = v + 1ULL;
  }
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 end = off + (u64)wvec[(l << 1) + 1ULL];
    u32 lneg = ((u32)l) ^ 1u;
    u64 p = off;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        if ((u64)ot < nlits && ot != lneg &&
            vals[l] == (i8)0 && vals[ot] == (i8)0 &&
            (fl[l >> 1] & FL_ACTIVE) != 0u &&
            (fl[ot >> 1] & FL_ACTIVE) != 0u) {
          map[l >> 1] = 1u;
          map[ot >> 1] = 1u;
        }
        p = p + 1ULL;
      } else {
        p = p + 2ULL;
      }
    }
    l = l + 1ULL;
  }
  u64 alen = h->arena_len;
  u64 pos = 0ULL;
  while (pos < alen) {
    if (pos + 3ULL > alen) { break; }
    u32 hdr = ar[pos];
    u32 csz = ar[pos + 2ULL];
    u64 npos = (u64)kissat_arena_next(h, (u32)pos);
    if ((hdr & PH_GARB) == 0u && csz >= 3u && pos + 3ULL + (u64)csz <= alen) {
      bool sat = false;
      bool has_dead = false;
      u32 ucnt = 0u;
      u32 i = 0u;
      while (i < csz) {
        u32 lit = ar[pos + 3ULL + (u64)i];
        if ((u64)lit < nlits) {
          i8 lv = vals[lit];
          if (lv > (i8)0) { sat = true; break; }
          if (lv == (i8)0) {
            if ((fl[lit >> 1] & FL_ACTIVE) == 0u) {
              has_dead = true;
            } else {
              ucnt = ucnt + 1u;
            }
          }
        }
        i = i + 1u;
      }
      if (!sat && !((hdr & PH_RED) != 0u && has_dead) && ucnt >= 1u) {
        i = 0u;
        while (i < csz) {
          u32 lit = ar[pos + 3ULL + (u64)i];
          if ((u64)lit < nlits && vals[lit] == (i8)0 &&
              (fl[lit >> 1] & FL_ACTIVE) != 0u) {
            map[lit >> 1] = 1u;
          }
          i = i + 1u;
        }
      }
    }
    pos = npos;
  }
}

u64 kissat_compact_assign_map(FullHdr *h) {
  u64 cv = h->cur_vars;
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *lvl = (u32 *)h->level;
  u32 *map = (u32 *)h->work_stk1;
  u32 *inv = (u32 *)h->work_stk2;
  u64 ncv = 0ULL;
  bool has_fixed = false;
  u64 v = 0ULL;
  while (v < cv) {
    if ((fl[v] & (FL_ELIM | FL_SUBST)) != 0u) {
      map[v] = 0xFFFFFFFFu;
    } else if (lvl[v] == 0u && vals[v << 1] != (i8)0) {
      if (!has_fixed) {
        has_fixed = true;
        map[v] = (u32)ncv;
        inv[ncv] = (u32)v;
        ncv = ncv + 1ULL;
      } else {
        map[v] = 0xFFFFFFFFu;
      }
    } else if ((fl[v] & FL_ACTIVE) != 0u) {
      map[v] = (u32)ncv;
      inv[ncv] = (u32)v;
      ncv = ncv + 1ULL;
    } else {
      map[v] = 0xFFFFFFFFu;
    }
    v = v + 1ULL;
  }
  return ncv;
}

bool kissat_compact_record_extend(FullHdr *h, u64 old_cv, u64 ncv) {
  if (ncv >= old_cv || h->extend_len > h->extend_cap) { return false; }
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *inv = (u32 *)h->work_stk2;
  u32 *ext = (u32 *)h->extend_stk;
  u64 nfix = 0ULL;
  u64 v = 0ULL;
  while (v < old_cv) {
    if (lvl[v] == 0u && vals[v << 1] != (i8)0) { nfix = nfix + 1ULL; }
    v = v + 1ULL;
  }
  u64 need = nfix + ncv + 1ULL;
  if (need > h->extend_cap - h->extend_len) { return false; }
  u64 p = h->extend_len;
  v = 0ULL;
  while (v < old_cv) {
    i8 vv = vals[v << 1];
    if (lvl[v] == 0u && vv != (i8)0) {
      u32 lit = ((u32)(v << 1)) | ((vv < (i8)0) ? 1u : 0u);
      ext[p] = lit | EXT_BLK_FLAG;
      p = p + 1ULL;
    }
    v = v + 1ULL;
  }
  ext[p] = EXT_BLK_FLAG | EXT_COMPACT_FLAG | ((u32)ncv & 0x3FFFFFFFu);
  p = p + 1ULL;
  u64 nv = 0ULL;
  while (nv < ncv) {
    ext[p] = inv[nv];
    p = p + 1ULL;
    nv = nv + 1ULL;
  }
  h->extend_len = p;
  return true;
}

void kissat_compact_binaries(FullHdr *h, u64 old_cv, u64 ncv) {
  u64 nlits = old_cv << 1;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *map = (u32 *)h->work_stk1;
  u32 *wvec = (u32 *)h->watch_vec;
  u32 *wstk = (u32 *)h->watch_stk;
  u64 kept = 0ULL;
  u64 l = 0ULL;
  while (l < nlits) {
    u64 off = (u64)wvec[l << 1];
    u64 sz = (u64)wvec[(l << 1) + 1ULL];
    if (sz == 0ULL) {
      wvec[l << 1] = 0u;
      l = l + 1ULL;
      continue;
    }
    bool keep_l = (map[l >> 1] != 0xFFFFFFFFu && !(lvl[l >> 1] == 0u && vals[l] != (i8)0));
    u64 p = off;
    u64 q = off;
    u64 end = off + sz;
    while (p < end) {
      u32 w0 = wstk[p];
      if ((w0 & PW_BIN_FLAG) != 0u) {
        u32 ot = w0 & PW_LIT_MASK;
        if (keep_l && (u64)ot < nlits && map[ot >> 1] != 0xFFFFFFFFu &&
            !(lvl[ot >> 1] == 0u && vals[ot] != (i8)0)) {
          u32 not_l = (map[ot >> 1] << 1) | (ot & 1u);
          wstk[q] = (not_l & PW_LIT_MASK) | PW_BIN_FLAG;
          q = q + 1ULL;
          kept = kept + 1ULL;
        }
        p = p + 1ULL;
      } else {
        p = p + 2ULL;
      }
    }
    u64 k = q;
    while (k < end) { wstk[k] = 0xFFFFFFFFu; k = k + 1ULL; }
    if (q == off) {
      wvec[l << 1] = 0u;
      wvec[(l << 1) + 1ULL] = 0u;
    } else {
      wvec[(l << 1) + 1ULL] = (u32)(q - off);
    }
    h->wusable = h->wusable + (end - q);
    l = l + 1ULL;
  }
  h->num_binary = kept >> 1;
  u64 v = 0ULL;
  while (v < old_cv) {
    u32 nv = map[v];
    if (nv != 0xFFFFFFFFu && (u64)nv != v) {
      u64 sw = v << 2;
      u64 dw = (u64)nv << 2;
      wvec[dw] = wvec[sw];
      wvec[dw + 1ULL] = wvec[sw + 1ULL];
      wvec[dw + 2ULL] = wvec[sw + 2ULL];
      wvec[dw + 3ULL] = wvec[sw + 3ULL];
    }
    v = v + 1ULL;
  }
  v = ncv;
  while (v < old_cv) {
    u64 wb = v << 2;
    wvec[wb] = 0u;
    wvec[wb + 1ULL] = 0u;
    wvec[wb + 2ULL] = 0u;
    wvec[wb + 3ULL] = 0u;
    v = v + 1ULL;
  }
}

u64 kissat_compact_arena(FullHdr *h, u64 old_cv) {
  u32 *ar = (u32 *)h->arena;
  i8 *vals = (i8 *)h->values;
  u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason;
  u32 *map = (u32 *)h->work_stk1;
  u64 nlits = old_cv << 1;
  u64 alen = h->arena_len;
  u64 src = 0ULL;
  u64 dst = 0ULL;
  u64 first_red = 0xFFFFFFFFULL;
  u64 irred = 0ULL;
  u64 redd = 0ULL;
  u64 status = 0ULL;
  while (src < alen) {
    if (src + 3ULL > alen) { break; }
    u32 hdr = ar[src];
    u32 old_sz = ar[src + 2ULL];
    u64 nsrc = (u64)kissat_arena_next(h, (u32)src);
    if ((hdr & PH_GARB) != 0u || old_sz < 3u || src + 3ULL + (u64)old_sz > alen) {
      src = nsrc;
      continue;
    }
    bool sat = false;
    u32 new_sz = 0u;
    u32 forced_v = 0xFFFFFFFFu;
    u32 other_old = 0xFFFFFFFFu;
    u32 i = 0u;
    while (i < old_sz) {
      u32 lit = ar[src + 3ULL + (u64)i];
      if ((u64)lit < nlits) {
        i8 lv = vals[lit];
        u32 llvl = lvl[lit >> 1];
        if (llvl == 0u && lv > (i8)0) { sat = true; break; }
        if (llvl == 0u && lv < (i8)0) { i = i + 1u; continue; }
        u32 nv = map[lit >> 1];
        if (nv == 0xFFFFFFFFu) { sat = true; break; }
        if ((hdr & PH_RSN) != 0u) {
          if (lv > (i8)0 && llvl > 0u && (u64)rsns[lit >> 1] == src) {
            forced_v = lit >> 1;
          } else {
            other_old = lit;
          }
        }
        ar[dst + 3ULL + (u64)new_sz] = (nv << 1) | (lit & 1u);
        new_sz = new_sz + 1u;
      }
      i = i + 1u;
    }
    if (sat) { src = nsrc; continue; }
    if (new_sz == 0u) { status = 2ULL; break; }
    if (new_sz == 1u) { src = nsrc; continue; }
    if (new_sz == 2u) {
      u32 l0 = ar[dst + 3ULL];
      u32 l1 = ar[dst + 4ULL];
      u32 b0 = (l1 & PW_LIT_MASK) | PW_BIN_FLAG;
      u32 b1 = (l0 & PW_LIT_MASK) | PW_BIN_FLAG;
      if (!kissat_push_watch(h, l0, b0, 0u, 1u) ||
          !kissat_push_watch(h, l1, b1, 0u, 1u)) {
        h->oom = 1ULL;
        status = 3ULL;
        break;
      }
      if (forced_v != 0xFFFFFFFFu && other_old != 0xFFFFFFFFu) {
        rsns[forced_v] = (other_old & PW_LIT_MASK) | PW_BIN_FLAG;
      }
      h->num_binary = h->num_binary + 1ULL;
      src = nsrc;
      continue;
    }
    if (forced_v != 0xFFFFFFFFu) {
      rsns[forced_v] = (u32)dst;
    }
    ar[dst] = hdr & (~(PH_SHRK | PH_RSN));
    ar[dst + 1ULL] = 2u;
    ar[dst + 2ULL] = new_sz;
    if ((hdr & PH_RED) != 0u) {
      if (first_red == 0xFFFFFFFFULL) { first_red = dst; }
      redd = redd + 1ULL;
    } else {
      irred = irred + 1ULL;
    }
    dst = dst + 3ULL + (u64)new_sz;
    src = nsrc;
  }
  h->arena_len = dst;
  h->arena_garbage = 0ULL;
  h->first_reducible = first_red;
  h->num_irred = irred;
  h->num_redundant = redd;
  u32 *ll = (u32 *)h->last_learned;
  u64 li = 0ULL;
  while (li < 16ULL) { ll[li] = 0xFFFFFFFFu; li = li + 1ULL; }
  return status;
}

void kissat_compact_variables(FullHdr *h, u64 old_cv, u64 ncv) {
  i8 *vals = (i8 *)h->values;
  u32 *fl = (u32 *)h->flags;
  u32 *lvl = (u32 *)h->level;
  u32 *rsns = (u32 *)h->reason;
  u32 *ftrl = (u32 *)h->frame_trail;
  u32 *fdec = (u32 *)h->frame_dec;
  i8 *ph = (i8 *)h->phases;
  i8 *ptgt = (i8 *)h->phases_target;
  i8 *pbst = (i8 *)h->phases_best;
  i8 *wbst = (i8 *)h->walk_best;
  u64 *sc = (u64 *)h->score;
  u32 *qs = (u32 *)h->q_stamp;
  u32 *qp = (u32 *)h->q_prev;
  u32 *qn = (u32 *)h->q_next;
  u32 *ps = (u32 *)h->pos;
  u32 *map = (u32 *)h->work_stk1;
  u32 *inv = (u32 *)h->work_stk2;
  u64 qsi_new = 0xFFFFFFFFULL;
  if (h->q_search_idx < old_cv) {
    u64 srch = h->q_search_idx;
    u64 qcur = h->q_first;
    u64 qst = 0ULL;
    while (qcur < old_cv && qst < old_cv) {
      u32 mv_q = map[qcur];
      if (mv_q != 0xFFFFFFFFu && qcur == srch) {
        srch = (u64)mv_q;
        qsi_new = srch;
      }
      qcur = (u64)qn[qcur];
      qst = qst + 1ULL;
    }
    if (qsi_new == 0xFFFFFFFFULL) { qsi_new = (u64)map[h->q_search_idx]; }
  }
  u64 mf_nv = 0xFFFFFFFFFFFFFFFFULL;
  i8 mf_val = (i8)0;
  u64 nv = 0ULL;
  while (nv < ncv) {
    u32 ov = inv[nv];
    i8 vv = vals[(u64)ov << 1];
    if (lvl[ov] == 0u && vv != (i8)0) {
      mf_nv = nv;
      mf_val = vv;
      break;
    }
    nv = nv + 1ULL;
  }
  u64 tgt_asg = 0ULL;
  u64 bst_asg = 0ULL;
  u64 n_unass = 0ULL;
  nv = 0ULL;
  while (nv < ncv) {
    u32 ov = inv[nv];
    fl[nv] = fl[ov];
    if (nv == mf_nv) {
      vals[nv << 1] = mf_val;
      vals[(nv << 1) | 1ULL] = (i8)(-mf_val);
      lvl[nv] = 0u;
      rsns[nv] = 0xFFFFFFFFu;
      ph[nv] = (i8)0;
      ptgt[nv] = (i8)0;
      pbst[nv] = (i8)0;
      wbst[nv] = (i8)1;
      sc[nv] = 0ULL;
      qs[nv] = 0u;
      qp[nv] = 0xFFFFFFFFu;
      qn[nv] = 0xFFFFFFFFu;
      ps[nv] = 0xFFFFFFFFu;
    } else {
      i8 vp = vals[(u64)ov << 1];
      i8 vn = vals[((u64)ov << 1) | 1ULL];
      vals[nv << 1] = vp;
      vals[(nv << 1) | 1ULL] = vn;
      if (vp == (i8)0) { n_unass = n_unass + 1ULL; }
      lvl[nv] = lvl[ov];
      u32 rv = rsns[ov];
      // -- local bugfix: (ablate exit_139) guard vp!=0, lvl>0, ov2<old_cv, mapped reason.
      if (vp != (i8)0 && lvl[ov] > 0u && rv != 0xFFFFFFFFu && (rv & PW_BIN_FLAG) != 0u) {
        u32 ot = rv & PW_LIT_MASK;
        u32 ov2 = ot >> 1;
        if ((u64)ov2 < old_cv && map[ov2] != 0xFFFFFFFFu) {
          u32 mo = (map[ov2] << 1) | (ot & 1u);
          rsns[nv] = (mo & PW_LIT_MASK) | PW_BIN_FLAG;
        } else {
          rsns[nv] = 0xFFFFFFFFu;
        }
      } else if (vp != (i8)0 && lvl[ov] > 0u) {
        rsns[nv] = rv;
      } else {
        rsns[nv] = 0xFFFFFFFFu;
      }
      ph[nv] = ph[ov];
      i8 tv = ptgt[ov];
      i8 bv = pbst[ov];
      ptgt[nv] = tv;
      pbst[nv] = bv;
      if (tv != (i8)0) { tgt_asg = tgt_asg + 1ULL; }
      if (bv != (i8)0) { bst_asg = bst_asg + 1ULL; }
      wbst[nv] = wbst[ov];
      sc[nv] = sc[ov];
      qs[nv] = qs[ov];
      ps[nv] = 0xFFFFFFFFu;
    }
    nv = nv + 1ULL;
  }
  u64 v = ncv;
  while (v < old_cv) {
    vals[v << 1] = (i8)0;
    vals[(v << 1) | 1ULL] = (i8)0;
    fl[v] = 0u;
    lvl[v] = 0u;
    rsns[v] = 0xFFFFFFFFu;
    sc[v] = 0ULL;
    ph[v] = (i8)0;
    ptgt[v] = (i8)0;
    pbst[v] = (i8)0;
    wbst[v] = (i8)1;
    qs[v] = 0u;
    qp[v] = 0xFFFFFFFFu;
    qn[v] = 0xFFFFFFFFu;
    ps[v] = 0xFFFFFFFFu;
    v = v + 1ULL;
  }
  ftrl[0] = 0u;
  fdec[0] = 0xFFFFFFFFu;
  if (h->cur_level > 0ULL) {
    u32 *trl = (u32 *)h->trail;
    u32 *tpos = (u32 *)h->trail_pos;
    u64 ti = 0ULL;
    while (ti < h->trail_end) {
      u32 tl = trl[ti];
      u32 mv = map[tl >> 1];
      u32 ml = (mv << 1) | (tl & 1u);
      trl[ti] = ml;
      tpos[mv] = (u32)ti;
      ti = ti + 1ULL;
    }
    u64 li = 1ULL;
    while (li <= h->cur_level) {
      u32 dl = fdec[li];
      u32 mv = map[dl >> 1];
      fdec[li] = (mv << 1) | (dl & 1u);
      li = li + 1ULL;
    }
  } else {
    h->trail_end = 0ULL;
    h->propagated = 0ULL;
  }
  h->q_search_idx = qsi_new;
  h->unflushed = 0ULL;
  h->confl_ref = 0xFFFFFFFFULL;
  h->confl_type = 0ULL;
  h->target_assigned = tgt_asg;
  h->best_assigned = bst_asg;
  u32 *gu_cp = (u32 *)h->glue_used;
  u32 slen = gu_cp[SWP_GU_SCHED_LEN];
  if (slen > 0u) {
    u64 ub_cp = (((h->max_vars + 1ULL) << 2) + 7ULL) & (~7ULL);
    u32 *swp_sched = (u32 *)(h->arena - ub_cp);
    u32 sq = 0u; u32 si = 0u;
    while (si < slen && (u64)si <= h->max_vars) {
      u32 ov_s = swp_sched[si];
      if ((u64)ov_s < old_cv) {
        u32 nv_s = map[ov_s];
        if (nv_s != 0xFFFFFFFFu && (u64)nv_s < ncv && (fl[nv_s] & FL_ACTIVE) != 0u) {
          swp_sched[sq] = nv_s;
          sq = sq + 1u;
        }
      }
      si = si + 1u;
    }
    gu_cp[SWP_GU_SCHED_LEN] = sq;
  }
  h->cur_vars = ncv;
  h->unassigned = n_unass;
  if (ncv < h->d.mv) { h->d.mv = ncv; h->bva_cap = h->max_vars - ncv; }
}

void kissat_compact_queue_sift(u32 *qs, u32 *ws, u64 start, u64 n) {
  u64 root = start;
  while (true) {
    u64 ch = (root << 1) + 1ULL;
    if (ch >= n) { break; }
    u32 cv = ws[ch];
    u32 cs = qs[cv];
    if (ch + 1ULL < n) {
      u32 sv = ws[ch + 1ULL];
      u32 ss = qs[sv];
      if (ss > cs || (ss == cs && sv < cv)) { ch = ch + 1ULL; cv = sv; cs = ss; }
    }
    u32 rv = ws[root];
    u32 rs = qs[rv];
    if (rs > cs || (rs == cs && rv <= cv)) { break; }
    ws[root] = cv;
    ws[ch] = rv;
    root = ch;
  }
}

void kissat_compact_queue(FullHdr *h, u64 ncv) {
  u32 *qs = (u32 *)h->q_stamp;
  u32 *qp = (u32 *)h->q_prev;
  u32 *qn = (u32 *)h->q_next;
  u32 *ws = (u32 *)h->wsort;
  u32 *fl = (u32 *)h->flags;
  u64 qlen = 0ULL;
  u64 i = 0ULL;
  while (i < ncv) {
    if ((fl[i] & FL_ACTIVE) != 0u) {
      ws[qlen] = (u32)i;
      qlen = qlen + 1ULL;
    } else {
      qp[i] = 0xFFFFFFFFu;
      qn[i] = 0xFFFFFFFFu;
      qs[i] = 0u;
    }
    i = i + 1ULL;
  }
  if (qlen == 0ULL) {
    h->q_first = 0xFFFFFFFFULL;
    h->q_last = 0xFFFFFFFFULL;
    h->q_search_idx = 0xFFFFFFFFULL;
    h->q_search_stamp = 0ULL;
    h->q_cur_stamp = 0ULL;
    return;
  }
  if (qlen > 1ULL) {
    u64 start = qlen >> 1;
    while (start > 0ULL) {
      start = start - 1ULL;
      kissat_compact_queue_sift(qs, ws, start, qlen);
    }
    u64 end = qlen - 1ULL;
    while (end > 0ULL) {
      u32 tmp = ws[0];
      ws[0] = ws[end];
      ws[end] = tmp;
      kissat_compact_queue_sift(qs, ws, 0ULL, end);
      end = end - 1ULL;
    }
  }
  i = 0ULL;
  while (i < qlen) {
    u32 v = ws[i];
    qp[v] = (i == 0ULL) ? 0xFFFFFFFFu : ws[i - 1ULL];
    qn[v] = (i + 1ULL >= qlen) ? 0xFFFFFFFFu : ws[i + 1ULL];
    qs[v] = (u32)(i + 1ULL);
    i = i + 1ULL;
  }
  h->q_first = (u64)ws[0];
  h->q_last = (u64)ws[qlen - 1ULL];
  if (h->q_search_idx < ncv && (fl[h->q_search_idx] & FL_ACTIVE) != 0u) {
    h->q_search_stamp = (u64)qs[h->q_search_idx];
  } else {
    h->q_search_idx = h->q_last;
    h->q_search_stamp = qlen;
  }
  h->q_cur_stamp = qlen;
}

void kissat_compact_heap_sift(u64 *sc, u32 *hp, u32 *ps, u64 start, u64 n) {
  u64 root = start;
  u32 rv = hp[start];
  u64 rsc = sc[rv];
  while (true) {
    u64 ch = (root << 1) + 1ULL;
    if (ch >= n) { break; }
    u32 cv = hp[ch];
    u64 cs = sc[cv];
    if (ch + 1ULL < n) {
      u32 sv = hp[ch + 1ULL];
      u64 ss = sc[sv];
      if (ss > cs) { ch = ch + 1ULL; cv = sv; cs = ss; }
    }
    if (rsc >= cs) { break; }
    hp[root] = cv;
    ps[cv] = (u32)root;
    root = ch;
  }
  hp[root] = rv;
  ps[rv] = (u32)root;
}

void kissat_compact_heap(FullHdr *h, u64 ncv) {
  u32 *hp = (u32 *)h->heap;
  u32 *ps = (u32 *)h->pos;
  u32 *fl = (u32 *)h->flags;
  u32 *map = (u32 *)h->work_stk1;
  u64 old_hlen = h->heap_len;
  // -- local bugfix: (V2 WP-7) clamp old_hlen <= h->max_vars for FrameCalc heap bounds.
  if (old_hlen > h->max_vars) { old_hlen = h->max_vars; }
  h->heap_len = 0ULL;
  u64 v = 0ULL;
  while (v < ncv) { ps[v] = 0xFFFFFFFFu; v = v + 1ULL; }
  u64 i = 0ULL;
  while (i < old_hlen) {
    u32 ov = hp[i];
    if ((u64)ov < h->max_vars) {
      u32 mv = map[ov];
      if (mv != 0xFFFFFFFFu && (u64)mv < ncv && (fl[mv] & FL_ACTIVE) != 0u) {
        kissat_push_heap(h, mv);
      }
    }
    i = i + 1ULL;
  }
}

u64 kissat_compact(FullHdr *h) {
  if (h->dense_mode != 0ULL) { return 1ULL; }
  u64 fst = kissat_compact_flush_trail(h);
  if (fst != 1ULL) { return fst; }
  u64 old_cv = h->cur_vars;
  if (old_cv == 0ULL) { return 1ULL; }
  u64 ncv = kissat_compact_assign_map(h);
  if (ncv == old_cv) { return 1ULL; }
  if (h->cur_level > 0ULL) {
    u32 *lvl = (u32 *)h->level;
    u32 *rsns = (u32 *)h->reason;
    u32 *trl = (u32 *)h->trail;
    u32 *fdec = (u32 *)h->frame_dec;
    u32 *map = (u32 *)h->work_stk1;
    u32 *ar = (u32 *)h->arena;
    u64 tend = h->trail_end;
    u64 alen = h->arena_len;
    bool ok = true;
    u64 li = 1ULL;
    while (li <= h->cur_level) {
      u32 dv = fdec[li] >> 1;
      if ((u64)dv >= old_cv || (u64)map[dv] >= ncv) { ok = false; }
      li = li + 1ULL;
    }
    u64 ti = 0ULL;
    while (ti < tend) {
      u32 v = trl[ti] >> 1;
      if ((u64)v >= old_cv || lvl[v] == 0u || (u64)map[v] >= ncv) {
        ok = false;
      } else {
        u32 r0 = rsns[v];
        if (r0 != 0xFFFFFFFFu) {
          if ((r0 & PW_BIN_FLAG) != 0u) {
            u32 ov2 = (r0 & PW_LIT_MASK) >> 1;
            if ((u64)ov2 >= old_cv || lvl[ov2] == 0u || (u64)map[ov2] >= ncv) { ok = false; }
          } else {
            u64 rpos = (u64)r0;
            if (rpos + 3ULL > alen) {
              ok = false;
            } else {
              u32 sz = ar[rpos + 2ULL];
              if (rpos + 3ULL + (u64)sz > alen) {
                ok = false;
              } else {
                u64 pos_cnt = 0ULL;
                u64 j = 0ULL;
                while (j < (u64)sz) {
                  u32 qv = ar[rpos + 3ULL + j] >> 1;
                  if ((u64)qv >= old_cv) {
                    ok = false;
                  } else if (lvl[qv] > 0u) {
                    if ((u64)map[qv] >= ncv) { ok = false; }
                    pos_cnt = pos_cnt + 1ULL;
                  }
                  j = j + 1ULL;
                }
                if (pos_cnt < 2ULL) { ok = false; }
              }
            }
          }
        }
      }
      ti = ti + 1ULL;
    }
    if (!ok) { return 1ULL; }
  }
  if (!kissat_compact_record_extend(h, old_cv, ncv)) { return 1ULL; }
  if (h->cur_level > 0ULL) { kissat_mark_reason_clauses_impl(h, true); }
  kissat_compact_binaries(h, old_cv, ncv);
  kissat_defrag_vectors(h);
  u64 ast = kissat_compact_arena(h, old_cv);
  kissat_compact_variables(h, old_cv, ncv);
  kissat_compact_queue(h, ncv);
  kissat_compact_heap(h, ncv);
  if (ast != 0ULL) {
    if (h->cur_level > 0ULL) {
      i8 *vals3 = (i8 *)h->values;
      u32 *lvl3 = (u32 *)h->level;
      u32 *rsn3 = (u32 *)h->reason;
      u64 v3 = 0ULL;
      while (v3 < ncv) {
        if (lvl3[v3] > 0u) {
          vals3[v3 << 1] = (i8)0;
          vals3[(v3 << 1) | 1ULL] = (i8)0;
          lvl3[v3] = 0u;
          rsn3[v3] = 0xFFFFFFFFu;
        }
        v3 = v3 + 1ULL;
      }
      h->cur_level = 0ULL;
      h->trail_end = 0ULL;
      h->propagated = 0ULL;
    }
    if (ast == 2ULL) { h->inconsistent = 1ULL; return 20ULL; }
    h->oom = 1ULL;
    return 0ULL;
  }
  if (!kissat_rewatch_arena(h, h->arena_len)) { h->oom = 1ULL; return 0ULL; }
  return 1ULL;
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Compact
