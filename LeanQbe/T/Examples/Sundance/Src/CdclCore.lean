/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.CdclCore`: Shared `C0++` 2WL + 1-UIP + VMTF/EVSIDS + `LRAT` + IPASIR-UP Core

Unified zero-recursion (`checkAcyclic == true`), `<= 6`-argument `C0++` CDCL engine shared across:
- **`KissatLrat`** (pure SAT + single-pass streaming binary `LRAT` proof emission on fixed carved
  workspaces, preserving `SUN-PERF-3` Focused VMTF / Stable EVSIDS + probing + LBD reduction),
- **`CdclT`** dynamic-variable IPASIR-UP CDCL(T) search (optional bump-arena growth of variables,
  clauses, and watch pools + external theory-clause batch ingestion + signed `i32` trail mirror),
- **`CdclT`** `STEP_SUB_LRAT` (`cd_emit_unsat_cpcp`) post-search binary `LRAT` refutation emitter.

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports; `0`
`PROB.ASSERTS` mutations per Audit R64).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.CdclCore

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. Shared CDCL Workspace & Watch-Pool Header (`sundance_cdcl_core.hpp`) -/

cpp0_header! "sundance_cdcl_core.hpp" "
#ifndef SUNDANCE_CDCL_CORE_HPP
#define SUNDANCE_CDCL_CORE_HPP

namespace sundance::cdcl {

static constexpr u32 CDCL_DEFAULT_CONFLS = 2000000u;
static constexpr u32 CDCL_MAX_LRAT_CID   = 134217720u;

static inline u64 cdcl_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u32 cdcl_abs_i32(i32 lit) {
  return static_cast<u32>((lit > 0) ? lit : -lit);
}

static inline u32 cdcl_from_i32(i32 lit) {
  return (cdcl_abs_i32(lit) << 1) | ((lit < 0) ? 1u : 0u);
}

static inline i32 cdcl_to_i32(u32 lit) {
  i32 v = static_cast<i32>(lit >> 1);
  return ((lit & 1u) == 0u) ? v : -v;
}

static inline u64 cdcl_pack_watch(u32 ref, u32 lit, u32 is_bin) {
  return (static_cast<u64>(ref) << 32) | (static_cast<u64>(lit) << 1) |
         static_cast<u64>(is_bin);
}

struct CdclCoreCtx {
  u32 mv, cap_mv, nc, n_slots, max_slots, next_cid;
  u32 pool_len, pool_cap, w_pool_top, w_pool_cap, w_guard;
  u32 trail_len, qhead, dec_lvl, learned_len, learned_lbd;
  u32 pending_uip_lit, pending_uip_ref;
  u32 vmtf_head, vmtf_tail, vmtf_search, cur_stamp;
  u32 seen_len, lvl_stamp, heap_size, stable_mode, prefer_low_var;
  u32 best_trail, target_trail, n_reduces, reduce_lim, n_rephased, rephase_lim, n_restarts;
  u32 oom, prf_oom, mode, enable_lrat, unsat, ext_first_ref, ext_end_ref;
  u64 ticks, score_inc, ema_fast, ema_slow, prf_pos, prf_cap, parse_pos;
  u64 dyn_base, dyn_cap;
  u64 *dyn_used;
  i32 *ext_assign, *ext_trail;
  u8  *prf_out;
  i8  *lvals, *phase, *target_ph, *best_ph;
  u8  *seen, *res_d;
  u32 *var_lvl, *var_rsn, *var_pos, *frame_dec;
  u32 *trail, *learned, *seen_stk, *hint_vars, *lvl_mark, *min_stk, *min_chk;
  u32 *vmtf_prev, *vmtf_next, *vmtf_stamp, *heap, *heap_pos;
  u64 *score;
  u32 *w_off, *w_len, *w_cap;
  u32 *cl_off, *cl_len, *cl_cid;
  u8  *cl_lbd, *cl_used;
  u64 *w_pool;
  u32 *lit_pool;

  inline u8 *dyn_alloc(u64 sz, u64 align) {
    if (dyn_used == nullptr) { return nullptr; }
    if (align == 0ULL) { align = 8ULL; }
    u64 u = *dyn_used;
    u64 rem = (dyn_base + u) & (align - 1ULL);
    u64 pad = (rem == 0ULL) ? 0ULL : (align - rem);
    if (u > dyn_cap || pad > dyn_cap - u) { return nullptr; }
    u64 off = u + pad;
    if (sz > dyn_cap - off) { return nullptr; }
    *dyn_used = off + sz;
    u8 *p = reinterpret_cast<u8 *>(dyn_base + off);
    for (u64 i = 0ULL; i < sz; i = i + 1ULL) { p[i] = 0u; }
    return p;
  }

  inline void mark_seen(u32 v) {
    if (seen[v] == 0u) {
      seen[v] = 1u;
      seen_stk[seen_len] = v;
      seen_len = seen_len + 1u;
    }
  }

  inline void clear_seen() {
    for (u32 i = 0u; i < seen_len; i = i + 1u) {
      u32 v = seen_stk[i];
      seen[v] = 0u;
      res_d[v] = 0u;
    }
    seen_len = 0u;
  }

  inline void emit_byte(u8 b) {
    if (prf_oom != 0u) { return; }
    if (prf_out == nullptr || prf_pos >= prf_cap) {
      prf_oom = 1u;
      if (mode != 0u) { oom = 1u; }
      return;
    }
    prf_out[prf_pos] = b;
    prf_pos = prf_pos + 1ULL;
  }

  inline void emit_leb128(u64 v) {
    if (prf_oom != 0u) { return; }
    while (v >= 128ULL) {
      emit_byte(static_cast<u8>((v & 127ULL) | 128ULL));
      v = v >> 7;
    }
    emit_byte(static_cast<u8>(v));
  }

  inline void assign_lit(u32 l, u32 lvl, u32 rsn) {
    u32 v = l >> 1;
    lvals[l] = static_cast<i8>(1);
    lvals[l ^ 1u] = static_cast<i8>(-1);
    phase[v] = ((l & 1u) == 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
    var_lvl[v] = lvl;
    var_rsn[v] = rsn;
    var_pos[v] = trail_len;
    trail[trail_len] = l;
    if (ext_assign != nullptr) {
      i32 lc = static_cast<i32>(lvl + 1u);
      ext_assign[v] = ((l & 1u) == 0u) ? lc : -lc;
      ext_trail[trail_len] = ((l & 1u) == 0u) ? static_cast<i32>(v) : -static_cast<i32>(v);
    }
    trail_len = trail_len + 1u;
  }

  inline void vmtf_bump(u32 v) {
    if (v == 0u || v > mv) { return; }
    if (v == vmtf_head) {
      cur_stamp = cur_stamp + 1u;
      vmtf_stamp[v] = cur_stamp;
      return;
    }
    u32 p = vmtf_prev[v];
    u32 n = vmtf_next[v];
    if (p != 0u) { vmtf_next[p] = n; }
    if (n != 0u) { vmtf_prev[n] = p; } else { vmtf_tail = p; }
    vmtf_prev[v] = 0u;
    vmtf_next[v] = vmtf_head;
    if (vmtf_head != 0u) { vmtf_prev[vmtf_head] = v; }
    vmtf_head = v;
    if (vmtf_tail == 0u) { vmtf_tail = v; }
    cur_stamp = cur_stamp + 1u;
    vmtf_stamp[v] = cur_stamp;
    if (lvals[v << 1] == static_cast<i8>(0)) { vmtf_search = v; }
  }
};

void cdcl_core_heap_insert(CdclCoreCtx &g, u32 v);
void cdcl_core_bump_var(CdclCoreCtx &g, u32 v);
void cdcl_core_bump_var_half(CdclCoreCtx &g, u32 v);
void cdcl_core_decay_scores(CdclCoreCtx &g);
u32  cdcl_core_peek_next_var(CdclCoreCtx &g);
u32  cdcl_core_pick_decision(CdclCoreCtx &g);
u32  cdcl_core_luby(u32 i);

bool cdcl_core_bind_var_slab(CdclCoreCtx *g, u8 *base, u32 cap_v);
static inline u64 cdcl_var_slab_bytes(u32 cap_v) {
  u64 nv1 = static_cast<u64>(cap_v + 2u);
  return cdcl_align8(nv1 * 2ULL) + 5ULL * cdcl_align8(nv1) +
         15ULL * cdcl_align8(nv1 * 4ULL) + 256ULL + 4ULL * cdcl_align8(nv1 * 8ULL);
}
bool cdcl_core_carve_fixed(CdclCoreCtx *g, u8 *base, u64 avail, u32 hdr_mv, u32 hdr_nc);
bool cdcl_core_ensure_clauses(CdclCoreCtx &g, u32 add_slots, u32 add_lits);
bool cdcl_core_watch_push(CdclCoreCtx &g, u32 li, u64 w);
bool cdcl_core_rebuild_watches(CdclCoreCtx &g);
u32  cdcl_core_init_watches(CdclCoreCtx &g);
void cdcl_core_backtrack_to(CdclCoreCtx &g, u32 bt_lvl);
u32  cdcl_core_bcp(CdclCoreCtx &g);

bool cdcl_core_reduce_db(CdclCoreCtx &g, u32 force_more, u32 confls);
bool cdcl_core_analyze_uip(CdclCoreCtx &g, u32 confl_ref);
void cdcl_core_commit_uip(CdclCoreCtx &g);
bool cdcl_core_analyze_and_emit(CdclCoreCtx &g, u32 confl_ref);
u32  cdcl_core_probe(CdclCoreCtx &g, u64 tick_budget);

bool cdcl_core_init_arena(CdclCoreCtx *g, u64 arena_base, u64 arena_cap,
                          u64 *arena_used, u32 cap_mv, u32 cap_slots);
bool cdcl_core_grow_vars(CdclCoreCtx *g, u32 new_cap_mv, i32 *ext_assign, i32 *ext_trail);
void cdcl_core_register_var(CdclCoreCtx &g, u32 v, i8 init_ph);
u32  cdcl_core_store_ext_clause(CdclCoreCtx &g, const i32 *lits, u32 n_lits);
void cdcl_core_order_top2(CdclCoreCtx &g, u32 off, u32 clen);
bool cdcl_core_prepare_ext_batch(CdclCoreCtx &g, const i32 *ext_lits,
                                 u32 read_pos, u32 write_pos);
u32  cdcl_core_commit_ext_batch(CdclCoreCtx &g);
bool cdcl_core_load_i32_clauses(CdclCoreCtx *g, u32 mv, u32 nc, const i32 *base_lits,
                                const u32 *base_offs, const u32 *base_lens);

u64  cdcl_core_solve_loaded(CdclCoreCtx &g, u32 max_confls, u32 allow_probe);

} // namespace sundance::cdcl

#endif
"

/-! ## 2. EVSIDS Binary Max-Heap, VMTF & Luby Heuristics (`cdcl_core_heur`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_heur "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

static inline bool cdcl_heap_gt(CdclCoreCtx const &g, u32 u, u32 v) {
  u64 su = g.score[u];
  u64 sv = g.score[v];
  if (su != sv) { return su > sv; }
  return (g.prefer_low_var != 0u) && (u < v);
}

static inline void cdcl_heap_sift_up(CdclCoreCtx &g, u32 idx) {
  u32 v = g.heap[idx];
  while (idx > 1u) {
    u32 par = idx >> 1;
    u32 pv = g.heap[par];
    if (!cdcl_heap_gt(g, v, pv)) { break; }
    g.heap[idx] = pv;
    g.heap_pos[pv] = idx;
    idx = par;
  }
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
}

static inline void cdcl_heap_sift_down(CdclCoreCtx &g, u32 idx) {
  u32 v = g.heap[idx];
  u32 sz = g.heap_size;
  while (true) {
    u32 ch = idx << 1;
    if (ch > sz) { break; }
    if (ch < sz && cdcl_heap_gt(g, g.heap[ch + 1u], g.heap[ch])) { ch = ch + 1u; }
    u32 cv = g.heap[ch];
    if (!cdcl_heap_gt(g, cv, v)) { break; }
    g.heap[idx] = cv;
    g.heap_pos[cv] = idx;
    idx = ch;
  }
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
}

void cdcl_core_heap_insert(CdclCoreCtx &g, u32 v) {
  if (v == 0u || v > g.mv || g.heap_pos[v] != 0u) { return; }
  u32 idx = g.heap_size + 1u;
  g.heap_size = idx;
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
  cdcl_heap_sift_up(g, idx);
}

static inline void cdcl_rescale_if_needed(CdclCoreCtx &g, u64 s) {
  if (s >= (1ULL << 58)) {
    for (u32 i = 1u; i <= g.mv; i = i + 1u) { g.score[i] = g.score[i] >> 30; }
    g.score_inc = g.score_inc >> 30;
    if (g.score_inc == 0ULL) { g.score_inc = 1ULL; }
    if (g.prefer_low_var != 0u) {
      u32 idx = g.heap_size >> 1;
      while (idx > 0u) { cdcl_heap_sift_down(g, idx); idx = idx - 1u; }
    }
  }
}

void cdcl_core_bump_var(CdclCoreCtx &g, u32 v) {
  if (v == 0u || v > g.mv) { return; }
  if (g.prefer_low_var == 0u) { g.vmtf_bump(v); }
  u64 s = g.score[v] + g.score_inc;
  g.score[v] = s;
  if (g.heap_pos[v] != 0u) { cdcl_heap_sift_up(g, g.heap_pos[v]); }
  cdcl_rescale_if_needed(g, s);
}

void cdcl_core_bump_var_half(CdclCoreCtx &g, u32 v) {
  if (v == 0u || v > g.mv) { return; }
  u64 inc = g.score_inc >> 1;
  if (inc == 0ULL) { inc = 1ULL; }
  u64 s = g.score[v] + inc;
  g.score[v] = s;
  if (g.heap_pos[v] != 0u) { cdcl_heap_sift_up(g, g.heap_pos[v]); }
  cdcl_rescale_if_needed(g, s);
}

void cdcl_core_decay_scores(CdclCoreCtx &g) {
  u64 delta = g.score_inc / 19ULL;
  if (delta == 0ULL) { delta = 1ULL; }
  g.score_inc = g.score_inc + delta;
  cdcl_rescale_if_needed(g, g.score_inc);
}

u32 cdcl_core_peek_next_var(CdclCoreCtx &g) {
  if (g.stable_mode == 0u) {
    u32 pick = g.vmtf_search;
    while (pick != 0u && g.lvals[pick << 1] != static_cast<i8>(0)) {
      pick = g.vmtf_next[pick];
    }
    g.vmtf_search = pick;
    return pick;
  }
  while (g.heap_size > 0u) {
    u32 top = g.heap[1];
    if (g.lvals[top << 1] == static_cast<i8>(0)) { return top; }
    u32 last = g.heap[g.heap_size];
    g.heap_size = g.heap_size - 1u;
    g.heap_pos[top] = 0u;
    if (g.heap_size > 0u) {
      g.heap[1] = last;
      g.heap_pos[last] = 1u;
      cdcl_heap_sift_down(g, 1u);
    }
  }
  return 0u;
}

u32 cdcl_core_pick_decision(CdclCoreCtx &g) {
  u32 pick = cdcl_core_peek_next_var(g);
  if (pick != 0u && g.stable_mode != 0u && g.heap_size > 0u && g.heap[1] == pick) {
    u32 last = g.heap[g.heap_size];
    g.heap_size = g.heap_size - 1u;
    g.heap_pos[pick] = 0u;
    if (g.heap_size > 0u) {
      g.heap[1] = last;
      g.heap_pos[last] = 1u;
      cdcl_heap_sift_down(g, 1u);
    }
  }
  return pick;
}

u32 cdcl_core_luby(u32 i) {
  u32 k = 1u;
  while (k < (1u << 30) && (k << 1) - 1u < i) { k = k << 1; }
  while (i != (k << 1) - 1u) {
    if (i >= k) { i = i - (k - 1u); }
    k = k >> 1;
  }
  return k;
}

} // namespace sundance::cdcl
"

/-! ## 3. Workspace Carving, Blocking-Literal 2WL Watch Pool & BCP (`cdcl_core_watch`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_watch "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

bool cdcl_core_bind_var_slab(CdclCoreCtx *g, u8 *base, u32 cap_v) {
  u64 nv1   = static_cast<u64>(cap_v + 2u);
  u64 b_lv  = cdcl_align8(nv1 * 2ULL);
  u64 b_i8  = cdcl_align8(nv1);
  u64 b_u32 = cdcl_align8(nv1 * 4ULL);
  u64 b_u64 = cdcl_align8(nv1 * 8ULL);
  u64 b_w32 = cdcl_align8(nv1 * 8ULL);
  u64 off   = 0ULL;
  i8  *nlv  = reinterpret_cast<i8 *>(base + off);  off = off + b_lv;
  i8  *nph  = reinterpret_cast<i8 *>(base + off);  off = off + b_i8;
  i8  *ntph = reinterpret_cast<i8 *>(base + off);  off = off + b_i8;
  i8  *nbph = reinterpret_cast<i8 *>(base + off);  off = off + b_i8;
  u8  *nsn  = base + off;                          off = off + b_i8;
  u8  *nrd  = base + off;                          off = off + b_i8;
  u32 *nvl  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nvr  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nvp  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nfd  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *ntr  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nlrn = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nsst = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nhv  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nlm  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nmst = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nmch = reinterpret_cast<u32 *>(base + off); off = off + 256ULL;
  u32 *nvpr = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nvnx = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nvst = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nhp  = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u32 *nhpo = reinterpret_cast<u32 *>(base + off); off = off + b_u32;
  u64 *nsc  = reinterpret_cast<u64 *>(base + off); off = off + b_u64;
  u32 *nwo  = reinterpret_cast<u32 *>(base + off); off = off + b_w32;
  u32 *nwl  = reinterpret_cast<u32 *>(base + off); off = off + b_w32;
  u32 *nwc  = reinterpret_cast<u32 *>(base + off);
  if (g->lvals != nullptr) {
    u32 wlim = (g->mv << 1) + 2u;
    for (u32 i = 0u; i < wlim; i = i + 1u) {
      nlv[i] = g->lvals[i]; nwo[i] = g->w_off[i]; nwl[i] = g->w_len[i]; nwc[i] = g->w_cap[i];
    }
    for (u32 i = 0u; i <= g->mv; i = i + 1u) {
      nph[i] = g->phase[i]; ntph[i] = g->target_ph[i]; nbph[i] = g->best_ph[i];
      nsn[i] = g->seen[i]; nrd[i] = g->res_d[i];
      nvl[i] = g->var_lvl[i]; nvr[i] = g->var_rsn[i]; nvp[i] = g->var_pos[i];
      nfd[i] = g->frame_dec[i]; nlm[i] = g->lvl_mark[i];
      nvpr[i] = g->vmtf_prev[i]; nvnx[i] = g->vmtf_next[i]; nvst[i] = g->vmtf_stamp[i];
      nhp[i] = g->heap[i]; nhpo[i] = g->heap_pos[i]; nsc[i] = g->score[i];
    }
    for (u32 i = 0u; i < g->trail_len; i = i + 1u) { ntr[i] = g->trail[i]; }
    for (u32 i = 0u; i < g->seen_len; i = i + 1u) { nsst[i] = g->seen_stk[i]; }
  }
  g->lvals = nlv; g->phase = nph; g->target_ph = ntph; g->best_ph = nbph;
  g->seen = nsn; g->res_d = nrd; g->var_lvl = nvl; g->var_rsn = nvr; g->var_pos = nvp;
  g->frame_dec = nfd; g->trail = ntr; g->learned = nlrn; g->seen_stk = nsst;
  g->hint_vars = nhv; g->lvl_mark = nlm; g->min_stk = nmst; g->min_chk = nmch;
  g->vmtf_prev = nvpr; g->vmtf_next = nvnx; g->vmtf_stamp = nvst;
  g->heap = nhp; g->heap_pos = nhpo; g->score = nsc;
  g->w_off = nwo; g->w_len = nwl; g->w_cap = nwc;
  g->cap_mv = cap_v;
  return true;
}

bool cdcl_core_carve_fixed(CdclCoreCtx *g, u8 *base, u64 avail, u32 hdr_mv, u32 hdr_nc) {
  u64 vfixed = cdcl_var_slab_bytes(hdr_mv);
  if (avail <= vfixed + 4096ULL) { return false; }
  u64 rem = avail - vfixed;
  u64 cl_budget = rem / 5ULL;
  u64 min_cl = (static_cast<u64>(hdr_nc) + 64ULL) * 16ULL;
  if (cl_budget < min_cl) { cl_budget = min_cl; }
  if (cl_budget + 2048ULL >= rem) { return false; }
  u64 max_s64 = cl_budget / 16ULL;
  if (max_s64 > 2097152ULL) { max_s64 = 2097152ULL; }
  if (max_s64 <= static_cast<u64>(hdr_nc) + 4ULL) { return false; }
  u32 max_s = static_cast<u32>(max_s64);
  u64 c_u32 = cdcl_align8(static_cast<u64>(max_s + 2u) * 4ULL);
  u64 c_u8  = cdcl_align8(static_cast<u64>(max_s + 2u));
  u64 c_tot = 3ULL * c_u32 + 2ULL * c_u8;
  if (rem <= c_tot + 2048ULL) { return false; }
  u64 pool_rem = rem - c_tot;
  u64 w_bytes = cdcl_align8((pool_rem * 9ULL) / 20ULL);
  u64 min_w_bytes = cdcl_align8(static_cast<u64>(max_s + 4u) * 4ULL);
  if (w_bytes < min_w_bytes) { w_bytes = min_w_bytes; }
  if (w_bytes + 1024ULL >= pool_rem) { return false; }
  u64 l_bytes = pool_rem - w_bytes;
  u8 *gb = reinterpret_cast<u8 *>(g);
  for (u64 z = 0ULL; z < sizeof(CdclCoreCtx); z = z + 1ULL) { gb[z] = 0u; }
  cdcl_core_bind_var_slab(g, base, hdr_mv);
  u64 off = vfixed;
  g->cl_off     = reinterpret_cast<u32 *>(base + off); off = off + c_u32;
  g->cl_len     = reinterpret_cast<u32 *>(base + off); off = off + c_u32;
  g->cl_cid     = reinterpret_cast<u32 *>(base + off); off = off + c_u32;
  g->cl_lbd     = base + off;                          off = off + c_u8;
  g->cl_used    = base + off;                          off = off + c_u8;
  g->w_pool     = reinterpret_cast<u64 *>(base + off); off = off + w_bytes;
  g->lit_pool   = reinterpret_cast<u32 *>(base + off);
  g->max_slots  = max_s;
  g->w_pool_cap = static_cast<u32>(w_bytes >> 3);
  g->w_guard    = (g->w_pool_cap >> 3);
  if (g->w_guard < 1024u) { g->w_guard = 1024u; }
  g->pool_cap    = static_cast<u32>(l_bytes >> 2);
  g->score_inc   = 1024ULL;
  g->reduce_lim  = 2000u;
  g->rephase_lim = 1000u;
  return true;
}

bool cdcl_core_ensure_clauses(CdclCoreCtx &g, u32 add_slots, u32 add_lits) {
  if (g.n_slots + add_slots >= g.max_slots) {
    if (g.dyn_used == nullptr) { return false; }
    u32 want_s = g.n_slots + add_slots + 2u;
    u32 ns = (g.max_slots < 64u) ? 64u : g.max_slots;
    if (*g.dyn_used * 2ULL >= g.dyn_cap && g.max_slots >= 16384u) {
      ns = g.max_slots + (g.max_slots >> 2) + (g.max_slots >> 3) + add_slots + 256u;
    } else { while (ns <= want_s && ns < 0x20000000u) { ns = ns << 1; } }
    if (ns <= want_s) { return false; }
    u64 cu32 = static_cast<u64>(ns + 2u) * 4ULL;
    u64 cu8  = static_cast<u64>(ns + 2u);
    u32 *no  = reinterpret_cast<u32 *>(g.dyn_alloc(cu32, 4ULL));
    u32 *nl  = reinterpret_cast<u32 *>(g.dyn_alloc(cu32, 4ULL));
    u32 *nc  = reinterpret_cast<u32 *>(g.dyn_alloc(cu32, 4ULL));
    u8  *nlb = g.dyn_alloc(cu8, 1ULL);
    u8  *nus = g.dyn_alloc(cu8, 1ULL);
    if (no == nullptr || nl == nullptr || nc == nullptr || nlb == nullptr || nus == nullptr) {
      return false;
    }
    if (g.cl_off != nullptr) {
      for (u32 i = 0u; i <= g.n_slots; i = i + 1u) {
        no[i] = g.cl_off[i]; nl[i] = g.cl_len[i]; nc[i] = g.cl_cid[i];
        nlb[i] = g.cl_lbd[i]; nus[i] = g.cl_used[i];
      }
    }
    g.cl_off = no; g.cl_len = nl; g.cl_cid = nc;
    g.cl_lbd = nlb; g.cl_used = nus; g.max_slots = ns;
  }
  if (static_cast<u64>(g.pool_len) + static_cast<u64>(add_lits) >
      static_cast<u64>(g.pool_cap)) {
    if (g.dyn_used == nullptr) { return false; }
    u32 want_p = g.pool_len + add_lits;
    u32 np = (g.pool_cap < 256u) ? 256u : g.pool_cap;
    if (*g.dyn_used * 2ULL >= g.dyn_cap && g.pool_cap >= 65536u) {
      np = g.pool_cap + (g.pool_cap >> 2) + (g.pool_cap >> 3) + add_lits + 1024u;
    } else { while (np < want_p && np < 0x40000000u) { np = np << 1; } }
    if (np < want_p) { return false; }
    u32 *nlp = reinterpret_cast<u32 *>(g.dyn_alloc(static_cast<u64>(np) * 4ULL, 4ULL));
    if (nlp == nullptr && g.dyn_used != nullptr && *g.dyn_used + 512ULL < g.dyn_cap) {
      u64 max_p = ((g.dyn_cap - *g.dyn_used - 64ULL) >> 1) >> 2;
      if (max_p < static_cast<u64>(want_p)) { max_p = (g.dyn_cap - *g.dyn_used - 64ULL) >> 2; }
      if (max_p >= static_cast<u64>(want_p) && max_p < 0x40000000ULL) {
        np = static_cast<u32>(max_p);
        nlp = reinterpret_cast<u32 *>(g.dyn_alloc(static_cast<u64>(np) * 4ULL, 4ULL));
      }
    }
    if (nlp == nullptr) { return false; }
    if (g.lit_pool != nullptr) {
      for (u32 i = 0u; i < g.pool_len; i = i + 1u) { nlp[i] = g.lit_pool[i]; }
    }
    g.lit_pool = nlp; g.pool_cap = np;
  }
  return true;
}

bool cdcl_core_watch_push(CdclCoreCtx &g, u32 li, u64 w) {
  u32 len = g.w_len[li];
  u32 cap = g.w_cap[li];
  if (len == cap) {
    u32 ncap = (cap == 0u) ? 4u : (cap << 1);
    if (ncap < cap) { g.oom = 1u; return false; }
    if (static_cast<u64>(g.w_pool_top) + static_cast<u64>(ncap) >
        static_cast<u64>(g.w_pool_cap)) {
      if (g.dyn_used == nullptr) { g.oom = 1u; return false; }
      u32 want_w = g.w_pool_top + ncap;
      u32 nw = (g.w_pool_cap < 256u) ? 256u : g.w_pool_cap;
      if (*g.dyn_used * 2ULL >= g.dyn_cap && g.w_pool_cap >= 65536u) {
        nw = g.w_pool_cap + (g.w_pool_cap >> 2) + (g.w_pool_cap >> 3) + ncap + 1024u;
      } else { while (nw < want_w && nw < 0x20000000u) { nw = nw << 1; } }
      if (nw < want_w) { g.oom = 1u; return false; }
      u64 *nwp = reinterpret_cast<u64 *>(g.dyn_alloc(static_cast<u64>(nw) * 8ULL, 8ULL));
      if (nwp == nullptr && *g.dyn_used + 512ULL < g.dyn_cap) {
        u64 max_w = (g.dyn_cap - *g.dyn_used - 64ULL) >> 3;
        if (max_w >= static_cast<u64>(want_w) && max_w < 0x20000000ULL) {
          nw = static_cast<u32>(max_w);
          nwp = reinterpret_cast<u64 *>(g.dyn_alloc(static_cast<u64>(nw) * 8ULL, 8ULL));
        }
      }
      if (nwp == nullptr) { g.oom = 1u; return false; }
      if (g.w_pool != nullptr) {
        for (u32 i = 0u; i < g.w_pool_cap; i = i + 1u) { nwp[i] = g.w_pool[i]; }
      }
      g.w_pool = nwp;
      g.w_pool_cap = nw;
      g.w_guard = (nw >> 3);
      if (g.w_guard < 1024u) { g.w_guard = 1024u; }
    }
    u32 noff = g.w_pool_top;
    u32 ooff = g.w_off[li];
    for (u32 i = 0u; i < len; i = i + 1u) { g.w_pool[noff + i] = g.w_pool[ooff + i]; }
    g.w_off[li] = noff;
    g.w_cap[li] = ncap;
    g.w_pool_top = noff + ncap;
  }
  g.w_pool[g.w_off[li] + len] = w;
  g.w_len[li] = len + 1u;
  return true;
}

static inline bool cdcl_cl_root_sat(CdclCoreCtx const &g, u32 ref) {
  if (g.dec_lvl != 0u) { return false; }
  u32 off = g.cl_off[ref];
  u32 len = g.cl_len[ref];
  for (u32 k = 0u; k < len; k = k + 1u) {
    if (g.lvals[g.lit_pool[off + k]] > static_cast<i8>(0)) { return true; }
  }
  return false;
}

bool cdcl_core_rebuild_watches(CdclCoreCtx &g) {
  u32 wlim = (g.mv << 1) + 2u;
  for (u32 li = 0u; li <= wlim; li = li + 1u) { g.w_len[li] = 0u; }
  u64 tot_w = 0ULL;
  for (u32 ref = 1u; ref <= g.n_slots; ref = ref + 1u) {
    if (g.cl_len[ref] >= 2u && !cdcl_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      g.w_len[g.lit_pool[off]] = g.w_len[g.lit_pool[off]] + 1u;
      g.w_len[g.lit_pool[off + 1u]] = g.w_len[g.lit_pool[off + 1u]] + 1u;
      tot_w = tot_w + 2ULL;
    }
  }
  if (tot_w > static_cast<u64>(g.w_pool_cap)) {
    if (g.dyn_used == nullptr || tot_w >= 0x20000000ULL) { g.oom = 1u; return false; }
    u32 nw = (g.w_pool_cap < 256u) ? 256u : g.w_pool_cap;
    while (static_cast<u64>(nw) < tot_w * 2ULL && nw < 0x20000000u) { nw = nw << 1; }
    u64 *nwp = reinterpret_cast<u64 *>(g.dyn_alloc(static_cast<u64>(nw) * 8ULL, 8ULL));
    if (nwp == nullptr) { g.oom = 1u; return false; }
    g.w_pool = nwp;
    g.w_pool_cap = nw;
    g.w_guard = (nw >> 3);
    if (g.w_guard < 1024u) { g.w_guard = 1024u; }
  }
  bool slack = (tot_w * 2ULL + static_cast<u64>(wlim) * 4ULL <= static_cast<u64>(g.w_pool_cap));
  u32 top = 0u;
  for (u32 li = 2u; li < wlim; li = li + 1u) {
    u32 cnt = g.w_len[li];
    u32 cap = slack ? ((cnt < 2u) ? 4u : (cnt + (cnt >> 1) + 2u)) : cnt;
    if (static_cast<u64>(top) + static_cast<u64>(cap) > static_cast<u64>(g.w_pool_cap)) {
      cap = cnt;
    }
    if (static_cast<u64>(top) + static_cast<u64>(cap) > static_cast<u64>(g.w_pool_cap)) {
      g.oom = 1u;
      return false;
    }
    g.w_off[li] = top;
    g.w_cap[li] = cap;
    g.w_len[li] = 0u;
    top = top + cap;
  }
  g.w_pool_top = top;
  for (u32 ref = 1u; ref <= g.n_slots; ref = ref + 1u) {
    if (g.cl_len[ref] == 2u && !cdcl_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      u32 a = g.lit_pool[off];
      u32 b = g.lit_pool[off + 1u];
      g.w_pool[g.w_off[a] + g.w_len[a]] = cdcl_pack_watch(ref, b, 1u);
      g.w_len[a] = g.w_len[a] + 1u;
      g.w_pool[g.w_off[b] + g.w_len[b]] = cdcl_pack_watch(ref, a, 1u);
      g.w_len[b] = g.w_len[b] + 1u;
    }
  }
  for (u32 ref = 1u; ref <= g.n_slots; ref = ref + 1u) {
    if (g.cl_len[ref] >= 3u && !cdcl_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      u32 a = g.lit_pool[off];
      u32 b = g.lit_pool[off + 1u];
      g.w_pool[g.w_off[a] + g.w_len[a]] = cdcl_pack_watch(ref, b, 0u);
      g.w_len[a] = g.w_len[a] + 1u;
      g.w_pool[g.w_off[b] + g.w_len[b]] = cdcl_pack_watch(ref, a, 0u);
      g.w_len[b] = g.w_len[b] + 1u;
    }
  }
  return true;
}

u32 cdcl_core_init_watches(CdclCoreCtx &g) {
  u32 wlim = (g.mv << 1) + 2u;
  i8 def_ph = (g.prefer_low_var != 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
  for (u32 i = 0u; i <= wlim; i = i + 1u) { g.lvals[i] = static_cast<i8>(0); }
  for (u32 v = 0u; v <= g.mv; v = v + 1u) {
    g.phase[v] = def_ph;
    g.target_ph[v] = static_cast<i8>(0);
    g.best_ph[v] = static_cast<i8>(0);
    g.seen[v] = 0u;
    g.res_d[v] = 0u;
    g.var_lvl[v] = 0u;
    g.var_rsn[v] = 0u;
    g.var_pos[v] = 0u;
    g.frame_dec[v] = 0u;
    g.lvl_mark[v] = 0u;
    g.score[v] = 0ULL;
    g.heap_pos[v] = 0u;
  }
  g.seen_len = 0u;
  g.lvl_stamp = 1u;
  g.vmtf_head = g.mv;
  g.vmtf_tail = (g.mv > 0u) ? 1u : 0u;
  g.vmtf_search = g.mv;
  g.cur_stamp = g.mv;
  g.heap_size = g.mv;
  for (u32 v = 1u; v <= g.mv; v = v + 1u) {
    g.vmtf_prev[v] = (v < g.mv) ? (v + 1u) : 0u;
    g.vmtf_next[v] = (v > 1u) ? (v - 1u) : 0u;
    g.vmtf_stamp[v] = v;
    g.heap[v] = v;
    g.heap_pos[v] = v;
  }
  g.trail_len = 0u;
  g.qhead = 0u;
  g.dec_lvl = 0u;
  for (u32 cid = 1u; cid <= g.nc; cid = cid + 1u) {
    u32 off = g.cl_off[cid];
    u32 len = g.cl_len[cid];
    bool taut = false;
    u32 wlen = 0u;
    for (u32 k = 0u; k < len; k = k + 1u) {
      u32 lit = g.lit_pool[off + k];
      u32 v = lit >> 1;
      u8 tag = ((lit & 1u) == 0u) ? 1u : 2u;
      if (g.seen[v] == tag) { continue; }
      if (g.seen[v] != 0u) { taut = true; break; }
      g.seen[v] = tag;
      g.lit_pool[off + wlen] = lit;
      wlen = wlen + 1u;
    }
    for (u32 k = 0u; k < wlen; k = k + 1u) { g.seen[g.lit_pool[off + k] >> 1] = 0u; }
    if (taut) {
      g.cl_len[cid] = 0u;
      g.cl_used[cid] = 255u;
      continue;
    }
    g.cl_len[cid] = wlen;
    if (wlen == 0u) { return cid; }
    if (wlen == 1u) {
      u32 l0 = g.lit_pool[off];
      i8 lv = g.lvals[l0];
      if (lv < static_cast<i8>(0)) { return cid; }
      if (lv == static_cast<i8>(0)) { g.assign_lit(l0, 0u, cid); }
    }
  }
  if (!cdcl_core_rebuild_watches(g)) { g.oom = 1u; }
  return 0u;
}

void cdcl_core_backtrack_to(CdclCoreCtx &g, u32 bt_lvl) {
  while (g.trail_len > 0u) {
    u32 top_lit = g.trail[g.trail_len - 1u];
    u32 tv = top_lit >> 1;
    if (g.var_lvl[tv] <= bt_lvl) { break; }
    g.lvals[top_lit] = static_cast<i8>(0);
    g.lvals[top_lit ^ 1u] = static_cast<i8>(0);
    g.var_lvl[tv] = 0u;
    g.var_rsn[tv] = 0u;
    if (g.ext_assign != nullptr) { g.ext_assign[tv] = 0; }
    if (g.vmtf_search == 0u || g.vmtf_stamp[tv] > g.vmtf_stamp[g.vmtf_search]) {
      g.vmtf_search = tv;
    }
    if (g.heap_pos[tv] == 0u) { cdcl_core_heap_insert(g, tv); }
    g.trail_len = g.trail_len - 1u;
  }
  if (g.qhead > g.trail_len) { g.qhead = g.trail_len; }
  g.dec_lvl = bt_lvl;
}

u32 cdcl_core_bcp(CdclCoreCtx &g) {
  while (g.qhead < g.trail_len) {
    if (g.w_pool_top + g.w_guard >= g.w_pool_cap) {
      if (!cdcl_core_rebuild_watches(g)) { return 0u; }
    }
    u32 p = g.trail[g.qhead];
    g.qhead = g.qhead + 1u;
    u32 flit = p ^ 1u;
    u32 base = g.w_off[flit];
    u32 end = base + g.w_len[flit];
    g.ticks = g.ticks + 1ULL + static_cast<u64>(end - base);
    u32 dst = base;
    u32 i = base;
    u32 confl = 0u;
    while (i < end) {
      u64 w = g.w_pool[i];
      i = i + 1u;
      u32 bl = static_cast<u32>((w >> 1) & 0x7FFFFFFFu);
      i8 bv = g.lvals[bl];
      if (bv > static_cast<i8>(0)) {
        g.w_pool[dst] = w;
        dst = dst + 1u;
        continue;
      }
      if ((w & 1ULL) != 0ULL) {
        u32 ref = static_cast<u32>(w >> 32);
        g.w_pool[dst] = w;
        dst = dst + 1u;
        if (bv < static_cast<i8>(0)) {
          confl = ref;
          break;
        }
        g.assign_lit(bl, g.dec_lvl, ref);
        continue;
      }
      u32 ref = static_cast<u32>(w >> 32);
      u32 off = g.cl_off[ref];
      u32 len = g.cl_len[ref];
      u32 *cl = g.lit_pool + off;
      u32 other = cl[0] ^ cl[1] ^ flit;
      if (g.lvals[other] > static_cast<i8>(0)) {
        g.w_pool[dst] = cdcl_pack_watch(ref, other, 0u);
        dst = dst + 1u;
        continue;
      }
      cl[0] = other;
      cl[1] = flit;
      bool moved = false;
      for (u32 k = 2u; k < len; k = k + 1u) {
        u32 cand = cl[k];
        if (g.lvals[cand] >= static_cast<i8>(0)) {
          cl[1] = cand;
          cl[k] = flit;
          cdcl_core_watch_push(g, cand, cdcl_pack_watch(ref, other, 0u));
          moved = true;
          break;
        }
      }
      if (!moved) {
        g.w_pool[dst] = cdcl_pack_watch(ref, other, 0u);
        dst = dst + 1u;
        if (g.lvals[other] < static_cast<i8>(0)) {
          confl = ref;
          break;
        }
        g.assign_lit(other, g.dec_lvl, ref);
      }
    }
    while (i < end) {
      g.w_pool[dst] = g.w_pool[i];
      dst = dst + 1u;
      i = i + 1u;
    }
    g.w_len[flit] = dst - base;
    if (confl != 0u || g.oom != 0u) { return confl; }
  }
  return 0u;
}

} // namespace sundance::cdcl
"

/-! ## 4. LBD Clause Reduction, 1-UIP + Minimization + `LRAT` & Probing (`cdcl_core_analyze`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_reduce "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

static u32 cdcl_isqrt_u64(u64 x) {
  u64 r = 0ULL;
  u64 bit = 1ULL << 30;
  while (bit > x) { bit = bit >> 2; }
  while (bit != 0ULL) {
    if (x >= r + bit) {
      x = x - (r + bit);
      r = (r >> 1) + bit;
    } else {
      r = r >> 1;
    }
    bit = bit >> 2;
  }
  return static_cast<u32>(r);
}

bool cdcl_core_reduce_db(CdclCoreCtx &g, u32 force_more, u32 confls) {
  if (g.dec_lvl != 0u) { cdcl_core_backtrack_to(g, 0u); }
  if (static_cast<u64>(g.n_slots + 2u) > static_cast<u64>(g.w_pool_cap) * 2ULL) {
    if (g.dyn_used == nullptr) { g.oom = 1u; return false; }
    u32 nw = g.n_slots + 64u;
    u64 *nwp = reinterpret_cast<u64 *>(g.dyn_alloc(static_cast<u64>(nw) * 8ULL, 8ULL));
    if (nwp == nullptr) { g.oom = 1u; return false; }
    g.w_pool = nwp;
    g.w_pool_cap = nw;
  }
  for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
    u32 rsn = g.var_rsn[g.trail[t] >> 1];
    if (rsn != 0u && rsn <= g.n_slots) { g.cl_used[rsn] = g.cl_used[rsn] | 128u; }
  }
  u32 *hist = reinterpret_cast<u32 *>(g.w_pool);
  for (u32 b = 0u; b < 32u; b = b + 1u) { hist[b] = 0u; }
  u32 n_cand = 0u;
  for (u32 ref = g.nc + 1u; ref <= g.n_slots; ref = ref + 1u) {
    u8 u = g.cl_used[ref];
    u32 len = g.cl_len[ref];
    if ((u & 128u) != 0u || len <= 2u || g.cl_lbd[ref] <= 2u) { continue; }
    if (g.cl_lbd[ref] <= 6u && (u & 127u) != 0u && force_more == 0u) { continue; }
    u32 b = (g.cl_lbd[ref] < 32u) ? static_cast<u32>(g.cl_lbd[ref]) : 31u;
    hist[b] = hist[b] + 1u;
    n_cand = n_cand + 1u;
  }
  u32 target_del = (force_more != 0u) ? ((n_cand * 3u) >> 2) : ((n_cand * 5u) >> 3);
  u32 cut_b = 32u;
  u32 acc = 0u;
  u32 b = 32u;
  while (b > 0u) {
    b = b - 1u;
    acc = acc + hist[b];
    cut_b = b;
    if (acc >= target_del) { break; }
  }
  u32 *remap = reinterpret_cast<u32 *>(g.w_pool);
  u32 new_slots = g.nc;
  u32 new_pool = 0u;
  for (u32 ref = 1u; ref <= g.nc; ref = ref + 1u) {
    remap[ref] = ref;
    g.cl_used[ref] = g.cl_used[ref] & 64u;
    u32 end_p = g.cl_off[ref] + g.cl_len[ref];
    if (end_p > new_pool) { new_pool = end_p; }
  }
  u32 deleted = 0u;
  for (u32 ref = g.nc + 1u; ref <= g.n_slots; ref = ref + 1u) {
    u8 u = g.cl_used[ref];
    u32 len = g.cl_len[ref];
    u8 lbd = g.cl_lbd[ref];
    bool locked = ((u & 128u) != 0u) || len <= 2u || lbd <= 2u;
    bool keep = locked;
    if (!keep) {
      if (lbd <= 6u && (u & 127u) != 0u && force_more == 0u) {
        keep = true;
      } else {
        u32 bk = (lbd < 32u) ? static_cast<u32>(lbd) : 31u;
        if (bk > cut_b || (bk == cut_b && deleted < target_del)) {
          deleted = deleted + 1u;
          remap[ref] = 0u;
          continue;
        }
        keep = true;
      }
    }
    u8 nu = (u & 127u);
    if (nu > 0u && !locked) { nu = nu - 1u; }
    new_slots = new_slots + 1u;
    remap[ref] = new_slots;
    u32 ooff = g.cl_off[ref];
    if (new_pool != ooff) {
      for (u32 j = 0u; j < len; j = j + 1u) { g.lit_pool[new_pool + j] = g.lit_pool[ooff + j]; }
    }
    g.cl_off[new_slots] = new_pool;
    g.cl_len[new_slots] = len;
    g.cl_cid[new_slots] = g.cl_cid[ref];
    g.cl_lbd[new_slots] = lbd;
    g.cl_used[new_slots] = nu;
    new_pool = new_pool + len;
  }
  for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
    u32 v = g.trail[t] >> 1;
    u32 rsn = g.var_rsn[v];
    if (rsn != 0u) { g.var_rsn[v] = remap[rsn]; }
  }
  g.n_slots = new_slots;
  g.pool_len = new_pool;
  g.n_reduces = g.n_reduces + 1u;
  u32 delta = cdcl_isqrt_u64(static_cast<u64>(g.n_reduces) * 1500000ULL);
  if (delta < 500u) { delta = 500u; }
  g.reduce_lim = confls + delta;
  return cdcl_core_rebuild_watches(g);
}

} // namespace sundance::cdcl
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_analyze "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

static inline void cdcl_bump_clause(CdclCoreCtx &g, u32 ref) {
  if (ref <= g.nc || g.cl_len[ref] <= 2u || g.cl_lbd[ref] == 0u) { return; }
  if (g.cl_used[ref] < 2u) { g.cl_used[ref] = 2u; }
  if (g.cl_lbd[ref] > 2u) {
    g.lvl_stamp = g.lvl_stamp + 1u;
    u32 st = g.lvl_stamp;
    u32 off = g.cl_off[ref];
    u32 len = g.cl_len[ref];
    u32 nlbd = 0u;
    for (u32 j = 0u; j < len; j = j + 1u) {
      u32 lv = g.var_lvl[g.lit_pool[off + j] >> 1];
      if (lv != 0u && g.lvl_mark[lv] != st) {
        g.lvl_mark[lv] = st;
        nlbd = nlbd + 1u;
      }
    }
    if (nlbd < static_cast<u32>(g.cl_lbd[ref])) {
      g.cl_lbd[ref] = (nlbd > 255u) ? 255u : static_cast<u8>(nlbd);
    }
  }
}

static bool cdcl_lit_redundant(CdclCoreCtx &g, u32 root_v, u32 lvl_st) {
  if (g.var_rsn[root_v] == 0u) { return false; }
  u32 sp = 1u;
  u32 chk_len = 0u;
  g.min_stk[0] = root_v;
  bool ok = true;
  while (sp > 0u && ok) {
    sp = sp - 1u;
    u32 v = g.min_stk[sp];
    u32 rsn = g.var_rsn[v];
    u32 roff = g.cl_off[rsn];
    u32 rlen = g.cl_len[rsn];
    for (u32 j = 0u; j < rlen; j = j + 1u) {
      u32 qv = g.lit_pool[roff + j] >> 1;
      if (qv == v) { continue; }
      u32 qlv = g.var_lvl[qv];
      if (qlv == 0u) {
        g.mark_seen(qv);
        continue;
      }
      u8 st = g.seen[qv];
      if (st == 1u || st == 2u || st == 4u) { continue; }
      if (st == 3u || g.var_rsn[qv] == 0u || g.lvl_mark[qlv] != lvl_st || chk_len >= 64u) {
        ok = false;
        break;
      }
      g.seen[qv] = 4u;
      g.min_chk[chk_len] = qv;
      chk_len = chk_len + 1u;
      g.min_stk[sp] = qv;
      sp = sp + 1u;
    }
  }
  if (ok) {
    g.seen[root_v] = 2u;
    g.res_d[root_v] = 2u;
    for (u32 i = 0u; i < chk_len; i = i + 1u) {
      u32 u = g.min_chk[i];
      g.seen[u] = 2u;
      g.res_d[u] = 2u;
      g.seen_stk[g.seen_len] = u;
      g.seen_len = g.seen_len + 1u;
    }
    return true;
  }
  for (u32 i = 0u; i < chk_len; i = i + 1u) {
    u32 u = g.min_chk[i];
    g.seen[u] = 3u;
    g.seen_stk[g.seen_len] = u;
    g.seen_len = g.seen_len + 1u;
  }
  return false;
}

static void cdcl_sort_hints_by_pos(CdclCoreCtx &g, u32 n) {
  u32 gap = 1u;
  while (gap < n / 3u) { gap = gap * 3u + 1u; }
  while (gap > 0u) {
    for (u32 i = gap; i < n; i = i + 1u) {
      u32 v = g.hint_vars[i];
      u32 pv = g.var_pos[v];
      u32 j = i;
      while (j >= gap && g.var_pos[g.hint_vars[j - gap]] > pv) {
        g.hint_vars[j] = g.hint_vars[j - gap];
        j = j - gap;
      }
      g.hint_vars[j] = v;
    }
    gap = gap / 3u;
  }
}

static bool cdcl_emit_empty_clause(CdclCoreCtx &g, u32 confl_ref) {
  g.unsat = 1u;
  g.pending_uip_lit = 0u;
  g.pending_uip_ref = 0u;
  if (g.enable_lrat == 0u) { return true; }
  g.clear_seen();
  u32 coff = g.cl_off[confl_ref];
  u32 clen = g.cl_len[confl_ref];
  for (u32 k = 0u; k < clen; k = k + 1u) { g.mark_seen(g.lit_pool[coff + k] >> 1); }
  for (u32 i = 0u; i < g.seen_len; i = i + 1u) {
    u32 v = g.seen_stk[i];
    u32 rsn = g.var_rsn[v];
    if (rsn != 0u) {
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 j = 0u; j < rlen; j = j + 1u) { g.mark_seen(g.lit_pool[roff + j] >> 1); }
    }
  }
  u32 n_hints = 0u;
  for (u32 i = 0u; i < g.seen_len; i = i + 1u) {
    u32 v = g.seen_stk[i];
    if (g.var_rsn[v] != 0u) {
      g.hint_vars[n_hints] = v;
      n_hints = n_hints + 1u;
    }
  }
  cdcl_sort_hints_by_pos(g, n_hints);
  g.emit_byte(97u); // 'a'
  g.emit_leb128(static_cast<u64>(g.next_cid) << 1);
  g.emit_byte(0u);
  for (u32 i = 0u; i < n_hints; i = i + 1u) {
    u32 rsn = g.var_rsn[g.hint_vars[i]];
    if (rsn <= g.nc) { g.cl_used[rsn] = g.cl_used[rsn] | 64u; }
    g.emit_leb128(static_cast<u64>(g.cl_cid[rsn]) << 1);
  }
  if (confl_ref <= g.nc) { g.cl_used[confl_ref] = g.cl_used[confl_ref] | 64u; }
  g.emit_leb128(static_cast<u64>(g.cl_cid[confl_ref]) << 1);
  g.emit_byte(0u);
  g.next_cid = g.next_cid + 1u;
  g.clear_seen();
  return g.oom == 0u && g.prf_oom == 0u;
}

bool cdcl_core_analyze_uip(CdclCoreCtx &g, u32 confl_ref) {
  u32 coff = g.cl_off[confl_ref];
  u32 clen = g.cl_len[confl_ref];
  if (g.dec_lvl > 0u) {
    u32 max_lv = 0u;
    for (u32 k = 0u; k < clen; k = k + 1u) {
      u32 lv = g.var_lvl[g.lit_pool[coff + k] >> 1];
      if (lv > max_lv) { max_lv = lv; }
    }
    if (max_lv < g.dec_lvl) { cdcl_core_backtrack_to(g, max_lv); }
  }
  if (g.dec_lvl == 0u) { return cdcl_emit_empty_clause(g, confl_ref); }
  g.clear_seen();
  cdcl_bump_clause(g, confl_ref);
  u32 open_d = 0u;
  u32 n_cand = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = g.lit_pool[coff + k] >> 1;
    if (g.seen[v] == 0u) {
      g.mark_seen(v);
      cdcl_core_bump_var(g, v);
      u32 lv = g.var_lvl[v];
      if (lv == g.dec_lvl) {
        open_d = open_d + 1u;
      } else if (lv > 0u) {
        g.learned[1u + n_cand] = v;
        n_cand = n_cand + 1u;
      }
    }
  }
  u32 uip_lit = 0u;
  u32 ti = g.trail_len;
  while (ti > 0u) {
    ti = ti - 1u;
    u32 tlit = g.trail[ti];
    u32 v = tlit >> 1;
    if (g.seen[v] == 0u || g.var_lvl[v] != g.dec_lvl) { continue; }
    if (open_d <= 1u) {
      uip_lit = tlit;
      break;
    }
    g.res_d[v] = 1u;
    open_d = open_d - 1u;
    u32 rsn = g.var_rsn[v];
    if (rsn != 0u) {
      cdcl_bump_clause(g, rsn);
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        u32 qv = g.lit_pool[roff + j] >> 1;
        if (g.seen[qv] == 0u) {
          g.mark_seen(qv);
          cdcl_core_bump_var(g, qv);
          u32 qlv = g.var_lvl[qv];
          if (qlv == g.dec_lvl) {
            open_d = open_d + 1u;
          } else if (qlv > 0u) {
            g.learned[1u + n_cand] = qv;
            n_cand = n_cand + 1u;
          }
        }
      }
    }
  }
  if (uip_lit == 0u) {
    g.clear_seen();
    return false;
  }
  g.lvl_stamp = g.lvl_stamp + 1u;
  u32 cand_st = g.lvl_stamp;
  for (u32 i = 0u; i < n_cand; i = i + 1u) {
    g.lvl_mark[g.var_lvl[g.learned[1u + i]]] = cand_st;
  }
  g.learned[0] = uip_lit ^ 1u;
  u32 out_len = 1u;
  u32 bt_lvl = 0u;
  u32 bt_idx = 1u;
  for (u32 i = 0u; i < n_cand; i = i + 1u) {
    u32 v = g.learned[1u + i];
    if (cdcl_lit_redundant(g, v, cand_st)) { continue; }
    u32 lv = g.var_lvl[v];
    g.learned[out_len] = g.trail[g.var_pos[v]] ^ 1u;
    if (lv > bt_lvl) {
      bt_lvl = lv;
      bt_idx = out_len;
    }
    out_len = out_len + 1u;
  }
  g.learned_len = out_len;
  u32 b_lim = (out_len < 16u) ? out_len : 16u;
  for (u32 j = 1u; j < b_lim; j = j + 1u) {
    u32 rsn = g.var_rsn[g.learned[j] >> 1];
    if (rsn != 0u && g.cl_len[rsn] <= 8u) {
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 k = 0u; k < rlen; k = k + 1u) {
        u32 qv = g.lit_pool[roff + k] >> 1;
        if (g.seen[qv] == 0u && g.var_lvl[qv] > 0u) { cdcl_core_bump_var_half(g, qv); }
      }
    }
  }
  if (out_len >= 2u && bt_idx != 1u) {
    u32 tmp = g.learned[1];
    g.learned[1] = g.learned[bt_idx];
    g.learned[bt_idx] = tmp;
  }
  g.lvl_stamp = g.lvl_stamp + 1u;
  u32 lbd_st = g.lvl_stamp;
  u32 lbd = 1u;
  for (u32 j = 1u; j < out_len; j = j + 1u) {
    u32 lv = g.var_lvl[g.learned[j] >> 1];
    if (g.lvl_mark[lv] != lbd_st) {
      g.lvl_mark[lv] = lbd_st;
      lbd = lbd + 1u;
    }
  }
  g.learned_lbd = lbd;
  if (!cdcl_core_ensure_clauses(g, 1u, out_len) ||
      (g.enable_lrat != 0u && g.next_cid >= CDCL_MAX_LRAT_CID)) {
    g.oom = 1u;
    g.clear_seen();
    return false;
  }
  u32 new_cid = g.next_cid;
  g.next_cid = new_cid + 1u;
  if (g.enable_lrat != 0u) {
    for (u32 i = 0u; i < g.seen_len; i = i + 1u) {
      u32 v = g.seen_stk[i];
      if (g.var_lvl[v] == 0u && g.seen[v] == 1u && g.var_rsn[v] != 0u) {
        u32 rsn = g.var_rsn[v];
        u32 roff = g.cl_off[rsn];
        u32 rlen = g.cl_len[rsn];
        for (u32 j = 0u; j < rlen; j = j + 1u) {
          u32 qv = g.lit_pool[roff + j] >> 1;
          if (g.var_lvl[qv] == 0u) { g.mark_seen(qv); }
        }
      }
    }
    u32 n_hints = 0u;
    for (u32 i = 0u; i < g.seen_len; i = i + 1u) {
      u32 v = g.seen_stk[i];
      if (g.var_rsn[v] != 0u &&
          ((g.var_lvl[v] == 0u && g.seen[v] == 1u) || g.res_d[v] != 0u)) {
        g.hint_vars[n_hints] = v;
        n_hints = n_hints + 1u;
      }
    }
    cdcl_sort_hints_by_pos(g, n_hints);
    g.emit_byte(97u); // 'a'
    g.emit_leb128(static_cast<u64>(new_cid) << 1);
    for (u32 j = 0u; j < out_len; j = j + 1u) { g.emit_leb128(static_cast<u64>(g.learned[j])); }
    g.emit_byte(0u);
    for (u32 i = 0u; i < n_hints; i = i + 1u) {
      u32 rsn = g.var_rsn[g.hint_vars[i]];
      if (rsn <= g.nc) { g.cl_used[rsn] = g.cl_used[rsn] | 64u; }
      g.emit_leb128(static_cast<u64>(g.cl_cid[rsn]) << 1);
    }
    if (confl_ref <= g.nc) { g.cl_used[confl_ref] = g.cl_used[confl_ref] | 64u; }
    g.emit_leb128(static_cast<u64>(g.cl_cid[confl_ref]) << 1);
    g.emit_byte(0u);
    if (g.oom != 0u) {
      g.clear_seen();
      return false;
    }
  }
  if (out_len >= 2u && g.w_pool_top + 64u + g.w_guard >= g.w_pool_cap) {
    if (!cdcl_core_rebuild_watches(g)) {
      g.clear_seen();
      return false;
    }
  }
  u32 new_ref = g.n_slots + 1u;
  g.n_slots = new_ref;
  u32 loff = g.pool_len;
  g.cl_off[new_ref] = loff;
  g.cl_len[new_ref] = out_len;
  g.cl_cid[new_ref] = new_cid;
  g.cl_lbd[new_ref] = (lbd > 255u) ? 255u : static_cast<u8>(lbd);
  g.cl_used[new_ref] = (lbd <= 6u) ? 1u : 0u;
  for (u32 j = 0u; j < out_len; j = j + 1u) { g.lit_pool[loff + j] = g.learned[j]; }
  g.pool_len = loff + out_len;
  if (out_len >= 2u) {
    u32 is_bin = (out_len == 2u) ? 1u : 0u;
    cdcl_core_watch_push(g, g.lit_pool[loff],
                         cdcl_pack_watch(new_ref, g.lit_pool[loff + 1u], is_bin));
    cdcl_core_watch_push(g, g.lit_pool[loff + 1u],
                         cdcl_pack_watch(new_ref, g.lit_pool[loff], is_bin));
  }
  cdcl_core_backtrack_to(g, bt_lvl);
  g.pending_uip_lit = uip_lit ^ 1u;
  g.pending_uip_ref = new_ref;
  cdcl_core_decay_scores(g);
  g.clear_seen();
  return g.oom == 0u;
}

void cdcl_core_commit_uip(CdclCoreCtx &g) {
  if (g.pending_uip_lit != 0u) {
    g.assign_lit(g.pending_uip_lit, g.dec_lvl, g.pending_uip_ref);
    g.pending_uip_lit = 0u;
    g.pending_uip_ref = 0u;
  }
}

bool cdcl_core_analyze_and_emit(CdclCoreCtx &g, u32 confl_ref) {
  if (!cdcl_core_analyze_uip(g, confl_ref)) { return false; }
  if (g.unsat == 0u) { cdcl_core_commit_uip(g); }
  return g.oom == 0u;
}

u32 cdcl_core_probe(CdclCoreCtx &g, u64 tick_budget) {
  if (g.dec_lvl != 0u) { cdcl_core_backtrack_to(g, 0u); }
  u64 start_ticks = g.ticks;
  for (u32 pass = 0u; pass < 3u; pass = pass + 1u) {
    u32 found_unit = 0u;
    for (u32 v = 1u; v <= g.mv; v = v + 1u) {
      if (g.ticks - start_ticks >= tick_budget) { return 0u; }
      if (g.lvals[v << 1] != static_cast<i8>(0)) { continue; }
      if (g.n_slots + 8u >= g.max_slots ||
          static_cast<u64>(g.pool_len) + static_cast<u64>(g.mv) + 16ULL >
              static_cast<u64>(g.pool_cap)) {
        return 0u;
      }
      for (u32 pol = 0u; pol < 2u; pol = pol + 1u) {
        if (g.lvals[v << 1] != static_cast<i8>(0)) { break; }
        u32 lit = (v << 1) | pol;
        u32 nlit = lit ^ 1u;
        if (g.w_len[nlit] == 0u || (g.w_pool[g.w_off[nlit]] & 1ULL) == 0ULL) { continue; }
        if (g.w_pool_top + g.w_guard >= g.w_pool_cap) {
          if (!cdcl_core_rebuild_watches(g)) { return 2u; }
        }
        g.dec_lvl = 1u;
        g.frame_dec[1] = v;
        g.assign_lit(lit, 1u, 0u);
        u32 confl = cdcl_core_bcp(g);
        if (g.oom != 0u) { return 2u; }
        if (confl != 0u) {
          if (!cdcl_core_analyze_and_emit(g, confl)) { return 2u; }
          found_unit = 1u;
          u32 c0 = cdcl_core_bcp(g);
          if (g.oom != 0u) { return 2u; }
          if (c0 != 0u) {
            if (!cdcl_core_analyze_and_emit(g, c0)) { return 2u; }
            return 1u;
          }
          break;
        }
        cdcl_core_backtrack_to(g, 0u);
      }
    }
    if (found_unit == 0u) { break; }
  }
  return 0u;
}

} // namespace sundance::cdcl
"

/-! ## 5. Dynamic Variable Growth, IPASIR-UP External Clauses & Arena Loader (`cdcl_core_ipasir`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_ipasir "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

static bool cdcl_alloc_var_tables(CdclCoreCtx *g, u32 cap_v) {
  u8 *slab = g->dyn_alloc(cdcl_var_slab_bytes(cap_v), 8ULL);
  return (slab != nullptr) && cdcl_core_bind_var_slab(g, slab, cap_v);
}

bool cdcl_core_init_arena(CdclCoreCtx *g, u64 arena_base, u64 arena_cap,
                          u64 *arena_used, u32 cap_mv, u32 cap_slots) {
  u8 *gb = reinterpret_cast<u8 *>(g);
  for (u64 z = 0ULL; z < sizeof(CdclCoreCtx); z = z + 1ULL) { gb[z] = 0u; }
  if (cap_mv < 32u) { cap_mv = 32u; }
  if (cap_slots < 64u) { cap_slots = 64u; }
  g->dyn_base = arena_base;
  g->dyn_cap  = arena_cap;
  g->dyn_used = arena_used;
  if (!cdcl_alloc_var_tables(g, cap_mv)) { return false; }
  u64 cu32 = static_cast<u64>(cap_slots + 2u) * 4ULL;
  u64 cu8  = static_cast<u64>(cap_slots + 2u);
  u32 wcap = (cap_slots > 32768u) ? (cap_slots * 2u) : (cap_slots * 4u);
  u32 pcap = wcap;
  g->cl_off   = reinterpret_cast<u32 *>(g->dyn_alloc(cu32, 4ULL));
  g->cl_len   = reinterpret_cast<u32 *>(g->dyn_alloc(cu32, 4ULL));
  g->cl_cid   = reinterpret_cast<u32 *>(g->dyn_alloc(cu32, 4ULL));
  g->cl_lbd   = g->dyn_alloc(cu8, 1ULL);
  g->cl_used  = g->dyn_alloc(cu8, 1ULL);
  g->w_pool   = reinterpret_cast<u64 *>(g->dyn_alloc(static_cast<u64>(wcap) * 8ULL, 8ULL));
  g->lit_pool = reinterpret_cast<u32 *>(g->dyn_alloc(static_cast<u64>(pcap) * 4ULL, 4ULL));
  if (g->cl_off == nullptr || g->cl_len == nullptr || g->cl_cid == nullptr ||
      g->cl_lbd == nullptr || g->cl_used == nullptr || g->w_pool == nullptr ||
      g->lit_pool == nullptr) {
    return false;
  }
  g->max_slots      = cap_slots;
  g->next_cid       = 1u;
  g->w_pool_cap     = wcap;
  g->w_guard        = (wcap >> 3);
  if (g->w_guard < 1024u) { g->w_guard = 1024u; }
  g->pool_cap       = pcap;
  g->lvl_stamp      = 1u;
  g->score_inc      = 1024ULL;
  g->stable_mode    = 1u;
  g->prefer_low_var = 1u;
  g->reduce_lim     = 4000u;
  g->rephase_lim    = 65536u;
  return true;
}

bool cdcl_core_grow_vars(CdclCoreCtx *g, u32 new_cap_mv, i32 *ext_assign, i32 *ext_trail) {
  g->ext_assign = ext_assign;
  g->ext_trail  = ext_trail;
  if (new_cap_mv <= g->cap_mv) { return true; }
  return cdcl_alloc_var_tables(g, new_cap_mv);
}

void cdcl_core_register_var(CdclCoreCtx &g, u32 v, i8 init_ph) {
  if (v == 0u || v > g.cap_mv) { return; }
  while (g.mv < v) {
    u32 nv = g.mv + 1u;
    g.mv = nv;
    g.lvals[nv << 1] = static_cast<i8>(0);
    g.lvals[(nv << 1) | 1u] = static_cast<i8>(0);
    g.phase[nv] = init_ph;
    g.target_ph[nv] = static_cast<i8>(0);
    g.best_ph[nv] = static_cast<i8>(0);
    g.seen[nv] = 0u;
    g.res_d[nv] = 0u;
    g.var_lvl[nv] = 0u;
    g.var_rsn[nv] = 0u;
    g.var_pos[nv] = 0u;
    g.frame_dec[nv] = 0u;
    g.lvl_mark[nv] = 0u;
    g.score[nv] = 0ULL;
    g.heap_pos[nv] = 0u;
    g.w_off[nv << 1] = 0u; g.w_len[nv << 1] = 0u; g.w_cap[nv << 1] = 0u;
    g.w_off[(nv << 1) | 1u] = 0u; g.w_len[(nv << 1) | 1u] = 0u; g.w_cap[(nv << 1) | 1u] = 0u;
    g.vmtf_prev[nv] = 0u;
    g.vmtf_next[nv] = g.vmtf_head;
    if (g.vmtf_head != 0u) { g.vmtf_prev[g.vmtf_head] = nv; } else { g.vmtf_tail = nv; }
    g.vmtf_head = nv;
    g.cur_stamp = g.cur_stamp + 1u;
    g.vmtf_stamp[nv] = g.cur_stamp;
    g.vmtf_search = nv;
    cdcl_core_heap_insert(g, nv);
  }
}

u32 cdcl_core_store_ext_clause(CdclCoreCtx &g, const i32 *lits, u32 n_lits) {
  if (n_lits == 0u) { g.unsat = 1u; return 0u; }
  if (!cdcl_core_ensure_clauses(g, 1u, n_lits)) { g.oom = 1u; return 0u; }
  u32 off = g.pool_len;
  u32 w = 0u;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    i32 sl = lits[i];
    if (sl == 0) { continue; }
    u32 ul = cdcl_from_i32(sl);
    if ((ul >> 1) > g.mv) { g.oom = 1u; return 0u; }
    bool dup = false;
    for (u32 j = 0u; j < w; j = j + 1u) {
      if (g.lit_pool[off + j] == (ul ^ 1u)) { return 0u; }
      if (g.lit_pool[off + j] == ul) { dup = true; break; }
    }
    if (!dup) {
      g.lit_pool[off + w] = ul;
      w = w + 1u;
    }
  }
  if (w == 0u) { g.unsat = 1u; return 0u; }
  u32 ref = g.n_slots + 1u;
  g.n_slots = ref;
  g.pool_len = off + w;
  g.cl_off[ref] = off;
  g.cl_len[ref] = w;
  g.cl_cid[ref] = g.next_cid;
  g.next_cid = g.next_cid + 1u;
  g.cl_lbd[ref] = 0u;
  g.cl_used[ref] = 0u;
  return ref;
}

static inline u32 cdcl_watch_rank(CdclCoreCtx const &g, u32 l) {
  i8 val = g.lvals[l];
  u32 lv = g.var_lvl[l >> 1];
  if (val > static_cast<i8>(0)) { return 0xC0000000u - ((lv < 0x3FFFFFFFu) ? lv : 0x3FFFFFFFu); }
  if (val == static_cast<i8>(0)) { return 0x80000000u; }
  return (lv < 0x7FFFFFFFu) ? lv : 0x7FFFFFFFu;
}

void cdcl_core_order_top2(CdclCoreCtx &g, u32 off, u32 clen) {
  for (u32 pos = 0u; pos < 2u; pos = pos + 1u) {
    u32 best = pos;
    u32 br = cdcl_watch_rank(g, g.lit_pool[off + pos]);
    for (u32 j = pos + 1u; j < clen; j = j + 1u) {
      u32 rj = cdcl_watch_rank(g, g.lit_pool[off + j]);
      if (rj > br) { best = j; br = rj; }
    }
    if (best != pos) {
      u32 tmp = g.lit_pool[off + pos];
      g.lit_pool[off + pos] = g.lit_pool[off + best];
      g.lit_pool[off + best] = tmp;
    }
  }
}

bool cdcl_core_prepare_ext_batch(CdclCoreCtx &g, const i32 *ext_lits,
                                 u32 read_pos, u32 write_pos) {
  u32 first_ref = g.n_slots + 1u;
  u32 cur = read_pos;
  while (cur < write_pos) {
    u32 start = cur;
    u32 len = 0u;
    while (start + len < write_pos && ext_lits[start + len] != 0) { len = len + 1u; }
    cur = (start + len < write_pos) ? (start + len + 1u) : write_pos;
    if (len == 0u) {
      g.unsat = 1u;
      g.ext_first_ref = 1u;
      g.ext_end_ref = 0u;
      return true;
    }
    cdcl_core_store_ext_clause(g, ext_lits + start, len);
    if (g.unsat != 0u || g.oom != 0u) {
      g.ext_first_ref = 1u;
      g.ext_end_ref = 0u;
      return g.oom == 0u;
    }
  }
  u32 end_ref = g.n_slots;
  g.ext_first_ref = first_ref;
  g.ext_end_ref = end_ref;
  if (first_ref > end_ref) { return true; }
  u32 min_bt = g.dec_lvl;
  for (u32 ref = first_ref; ref <= end_ref; ref = ref + 1u) {
    u32 off = g.cl_off[ref];
    u32 clen = g.cl_len[ref];
    if (clen == 1u) {
      u32 l0 = g.lit_pool[off];
      i8 v0 = g.lvals[l0];
      u32 lv0 = g.var_lvl[l0 >> 1];
      if (v0 < static_cast<i8>(0) && lv0 == 0u) { g.unsat = 1u; return true; }
      if (!(v0 > static_cast<i8>(0) && lv0 == 0u)) { min_bt = 0u; }
    } else {
      if (g.w_pool_top + (g.w_guard >> 2) + 64u >= g.w_pool_cap) {
        u32 sv = g.n_slots; g.n_slots = ref - 1u;
        bool rok = cdcl_core_rebuild_watches(g);
        g.n_slots = sv;
        if (!rok) { return 0u; }
      }
      cdcl_core_order_top2(g, off, clen);
      u32 l0 = g.lit_pool[off];
      u32 l1 = g.lit_pool[off + 1u];
      i8 v0 = g.lvals[l0];
      i8 v1 = g.lvals[l1];
      if (v1 < static_cast<i8>(0)) {
        u32 max_fl = g.var_lvl[l1 >> 1];
        if (v0 == static_cast<i8>(0) || (v0 > static_cast<i8>(0) && g.var_lvl[l0 >> 1] > max_fl)) {
          if (max_fl < min_bt) { min_bt = max_fl; }
        } else if (v0 < static_cast<i8>(0)) {
          u32 top_fl = g.var_lvl[l0 >> 1];
          if (top_fl == 0u) { g.unsat = 1u; return true; }
          u32 req = (max_fl < top_fl) ? max_fl : top_fl;
          if (req < min_bt) { min_bt = req; }
        }
      }
    }
  }
  if (min_bt < g.dec_lvl) { cdcl_core_backtrack_to(g, min_bt); }
  return true;
}

u32 cdcl_core_commit_ext_batch(CdclCoreCtx &g) {
  if (g.unsat != 0u || g.ext_first_ref > g.ext_end_ref) { return 0u; }
  u32 batch_cnt = g.ext_end_ref - g.ext_first_ref + 1u;
  if (static_cast<u64>(g.w_pool_top) + static_cast<u64>(batch_cnt) * 2ULL +
          static_cast<u64>(g.w_guard) >= static_cast<u64>(g.w_pool_cap)) {
    u32 saved_slots = g.n_slots;
    g.n_slots = g.ext_first_ref - 1u;
    bool ok = cdcl_core_rebuild_watches(g);
    g.n_slots = saved_slots;
    if (!ok) { return 0u; }
  }
  u32 conflict_ref = 0u;
  u32 conflict_lvl = g.dec_lvl + 1u;
  for (u32 ref = g.ext_first_ref; ref <= g.ext_end_ref; ref = ref + 1u) {
    u32 off = g.cl_off[ref];
    u32 clen = g.cl_len[ref];
    if (clen == 1u) {
      u32 l0 = g.lit_pool[off];
      i8 v0 = g.lvals[l0];
      if (v0 < static_cast<i8>(0)) {
        if (g.dec_lvl == 0u) { g.unsat = 1u; return 0u; }
        conflict_ref = ref;
        conflict_lvl = g.dec_lvl;
      } else if (v0 == static_cast<i8>(0)) {
        g.assign_lit(l0, g.dec_lvl, ref);
      }
    } else {
      if (g.w_pool_top + (g.w_guard >> 2) + 64u >= g.w_pool_cap) {
        u32 sv = g.n_slots; g.n_slots = ref - 1u;
        bool rok = cdcl_core_rebuild_watches(g);
        g.n_slots = sv;
        if (!rok) { return 0u; }
      }
      cdcl_core_order_top2(g, off, clen);
      u32 l0 = g.lit_pool[off];
      u32 l1 = g.lit_pool[off + 1u];
      u32 is_bin = (clen == 2u) ? 1u : 0u;
      cdcl_core_watch_push(g, l0, cdcl_pack_watch(ref, l1, is_bin));
      cdcl_core_watch_push(g, l1, cdcl_pack_watch(ref, l0, is_bin));
      if (g.oom != 0u) { return 0u; }
      i8 v0 = g.lvals[l0];
      i8 v1 = g.lvals[l1];
      if (v1 < static_cast<i8>(0)) {
        if (v0 == static_cast<i8>(0)) {
          g.assign_lit(l0, g.dec_lvl, ref);
        } else if (v0 < static_cast<i8>(0)) {
          u32 top_fl = g.var_lvl[l0 >> 1];
          if (top_fl == 0u) { g.unsat = 1u; return 0u; }
          if (conflict_ref == 0u || top_fl < conflict_lvl) {
            conflict_ref = ref;
            conflict_lvl = top_fl;
          }
        }
      }
    }
  }
  g.ext_first_ref = 1u;
  g.ext_end_ref = 0u;
  if (conflict_ref != 0u && g.dec_lvl > conflict_lvl) {
    cdcl_core_backtrack_to(g, conflict_lvl);
  }
  return conflict_ref;
}

bool cdcl_core_load_i32_clauses(CdclCoreCtx *g, u32 mv, u32 nc, const i32 *base_lits,
                                const u32 *base_offs, const u32 *base_lens) {
  if (nc == 0u) { return false; }
  u64 tot_lits = 0ULL;
  for (u32 ci = 0u; ci < nc; ci = ci + 1u) { tot_lits = tot_lits + base_lens[ci]; }
  if (tot_lits >= 0x20000000ULL) { return false; }
  g->trail_len       = 0u;
  g->qhead           = 0u;
  g->dec_lvl         = 0u;
  g->n_slots         = 0u;
  g->pool_len        = 0u;
  g->w_pool_top      = 0u;
  g->seen_len        = 0u;
  g->pending_uip_lit = 0u;
  g->pending_uip_ref = 0u;
  g->unsat           = 0u;
  g->oom             = 0u;
  g->prf_oom         = 0u;
  g->ticks           = 0ULL;
  g->score_inc       = 1024ULL;
  g->n_reduces       = 0u;
  g->n_restarts      = 0u;
  g->n_rephased      = 0u;
  g->best_trail      = 0u;
  g->target_trail    = 0u;
  g->ext_assign      = nullptr;
  g->ext_trail       = nullptr;
  if (g->lvals == nullptr || g->cap_mv < mv) {
    if (!cdcl_alloc_var_tables(g, mv)) { return false; }
  }
  if (!cdcl_core_ensure_clauses(*g, nc + 16u, static_cast<u32>(tot_lits) + 64u)) { return false; }
  g->prf_pos        = 0ULL;
  g->mv             = mv;
  g->nc             = nc;
  g->enable_lrat    = 1u;
  g->mode           = 1u;
  g->stable_mode    = 1u;
  g->prefer_low_var = 1u;
  g->reduce_lim     = 4000u;
  g->rephase_lim    = 65536u;
  g->pool_len       = 0u;
  for (u32 ci = 0u; ci < nc; ci = ci + 1u) {
    u32 cid = ci + 1u;
    u32 start = g->pool_len;
    u32 boff = base_offs[ci];
    u32 blen = base_lens[ci];
    for (u32 k = 0u; k < blen; k = k + 1u) {
      i32 sl = base_lits[boff + k];
      if (sl == 0) { continue; }
      u32 v = cdcl_abs_i32(sl);
      if (v > mv) { return false; }
      g->lit_pool[g->pool_len] = cdcl_from_i32(sl);
      g->pool_len = g->pool_len + 1u;
    }
    g->cl_off[cid] = start;
    g->cl_len[cid] = g->pool_len - start;
    g->cl_cid[cid] = cid;
    g->cl_lbd[cid] = 0u;
    g->cl_used[cid] = 0u;
  }
  g->n_slots = nc;
  g->next_cid = nc + 1u;
  return true;
}

} // namespace sundance::cdcl
"

/-! ## 6. Dual-Mode Pure-SAT + Streaming Binary `LRAT` Search Loop (`cdcl_core_solve`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) cdcl_core_solve "
#include \"sundance_cdcl_core.hpp\"

namespace sundance::cdcl {

static u32 cdcl_ilog10(u32 x) {
  u32 r = 1u;
  while (x >= 10u) { x = x / 10u; r = r + 1u; }
  return r;
}

static void cdcl_restart(CdclCoreCtx &g) {
  if (g.dec_lvl == 0u) { return; }
  g.n_restarts = g.n_restarts + 1u;
  u32 nv = cdcl_core_peek_next_var(g);
  u32 reuse = 0u;
  if (nv != 0u) {
    if (g.stable_mode == 0u) {
      u32 lim = g.vmtf_stamp[nv];
      while (reuse < g.dec_lvl) {
        u32 dv = g.frame_dec[reuse + 1u];
        if (g.vmtf_stamp[dv] <= lim) { break; }
        reuse = reuse + 1u;
      }
    } else {
      u64 lim = g.score[nv];
      while (reuse < g.dec_lvl) {
        u32 dv = g.frame_dec[reuse + 1u];
        if (g.score[dv] <= lim) { break; }
        reuse = reuse + 1u;
      }
    }
  }
  if (reuse < g.dec_lvl) { cdcl_core_backtrack_to(g, reuse); }
}

static void cdcl_rephase(CdclCoreCtx &g, u32 confls) {
  if (g.dec_lvl > 0u) { cdcl_core_backtrack_to(g, 0u); }
  g.n_rephased = g.n_rephased + 1u;
  u32 step = (g.n_rephased - 1u) & 3u;
  if (step == 0u) {
    for (u32 v = 1u; v <= g.mv; v = v + 1u) {
      if (g.best_ph[v] != static_cast<i8>(0)) { g.phase[v] = g.best_ph[v]; }
    }
    g.best_trail = 0u;
  } else if (step == 1u) {
    for (u32 v = 1u; v <= g.mv; v = v + 1u) { g.phase[v] = static_cast<i8>(-g.phase[v]); }
  } else if (step == 2u) {
    for (u32 v = 1u; v <= g.mv; v = v + 1u) { g.phase[v] = static_cast<i8>(-1); }
  } else {
    for (u32 v = 1u; v <= g.mv; v = v + 1u) { g.phase[v] = static_cast<i8>(1); }
  }
  for (u32 v = 1u; v <= g.mv; v = v + 1u) { g.target_ph[v] = g.phase[v]; }
  g.target_trail = 0u;
  u32 delta = 1000u * g.n_rephased;
  if (delta > 65536u) { delta = 65536u; }
  g.rephase_lim = confls + delta;
}

u64 cdcl_core_solve_loaded(CdclCoreCtx &g, u32 max_confls, u32 allow_probe) {
  u32 init_confl = cdcl_core_init_watches(g);
  if (g.oom != 0u) { return 0ULL; }
  if (init_confl != 0u) {
    return cdcl_core_analyze_and_emit(g, init_confl) ? 20ULL : 0ULL;
  }
  u32 init_bcp = cdcl_core_bcp(g);
  if (g.oom != 0u) { return 0ULL; }
  if (init_bcp != 0u) {
    return cdcl_core_analyze_and_emit(g, init_bcp) ? 20ULL : 0ULL;
  }
  if (allow_probe != 0u && g.mv >= 64u && max_confls >= 256u) {
    u32 pr = cdcl_core_probe(g, 500000ULL);
    if (pr == 1u) { return 20ULL; }
    if (pr == 2u) { return 0ULL; }
  }
  u32 confls = 0u;
  u32 restart_lim = 8u;
  u32 stable_luby = 1u;
  u32 luby_unit = (g.prefer_low_var != 0u) ? 64u : 1024u;
  u32 next_stable_rst = luby_unit;
  u32 focused_win = 1500u;
  u32 mode_confl_lim = focused_win;
  u64 mode_saved_ticks = g.ticks;
  u64 mode_tick_lim = 0ULL;
  u32 probe_done = (allow_probe == 0u) ? 1u : 0u;
  while (confls < max_confls) {
    if (g.w_pool_top + g.w_guard >= g.w_pool_cap) {
      if (!cdcl_core_rebuild_watches(g)) { return 0ULL; }
    }
    u32 confl = cdcl_core_bcp(g);
    if (g.oom != 0u) { return 0ULL; }
    if (confl != 0u) {
      confls = confls + 1u;
      if (g.best_trail == 0u || g.trail_len > g.best_trail + 16u) {
        g.best_trail = g.trail_len;
        for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
          u32 tl = g.trail[t];
          g.best_ph[tl >> 1] = ((tl & 1u) == 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
        }
      }
      if (g.stable_mode != 0u && (g.target_trail == 0u || g.trail_len > g.target_trail + 8u)) {
        g.target_trail = g.trail_len;
        for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
          u32 tl = g.trail[t];
          g.target_ph[tl >> 1] = ((tl & 1u) == 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
        }
      }
      bool was_lvl0 = (g.dec_lvl == 0u);
      if (!was_lvl0 && g.dyn_used == nullptr &&
          (g.n_slots + 4u >= g.max_slots ||
           static_cast<u64>(g.pool_len) + static_cast<u64>(g.mv) + 16ULL >
               static_cast<u64>(g.pool_cap))) {
        if (!cdcl_core_reduce_db(g, 1u, confls)) { return 0ULL; }
        if (g.n_slots + 2u >= g.max_slots ||
            static_cast<u64>(g.pool_len) + static_cast<u64>(g.mv) + 8ULL >
                static_cast<u64>(g.pool_cap)) {
          return 0ULL;
        }
        continue;
      }
      if (!cdcl_core_analyze_and_emit(g, confl)) { return 0ULL; }
      if (was_lvl0 || g.unsat != 0u) { return 20ULL; }
      u64 lbd_fp = static_cast<u64>(g.learned_lbd) << 20;
      if (confls == 1u) {
        g.ema_fast = lbd_fp;
        g.ema_slow = lbd_fp;
      } else {
        u32 fsh = (confls < 32u) ? 2u : 5u;
        u32 ssh = (confls < 64u) ? 4u : ((confls < 1024u) ? 8u : 15u);
        if (lbd_fp >= g.ema_fast) { g.ema_fast = g.ema_fast + ((lbd_fp - g.ema_fast) >> fsh); }
        else { g.ema_fast = g.ema_fast - ((g.ema_fast - lbd_fp) >> fsh); }
        if (lbd_fp >= g.ema_slow) { g.ema_slow = g.ema_slow + ((lbd_fp - g.ema_slow) >> ssh); }
        else { g.ema_slow = g.ema_slow - ((g.ema_slow - lbd_fp) >> ssh); }
      }
      if (probe_done == 0u && confls >= 3000u && g.mv >= 64u) {
        probe_done = 1u;
        u32 pr = cdcl_core_probe(g, 2000000ULL);
        if (pr == 1u) { return 20ULL; }
        if (pr == 2u) { return 0ULL; }
      } else if (g.prefer_low_var == 0u && g.stable_mode == 0u && confls >= mode_confl_lim) {
        g.stable_mode = 1u;
        u64 dticks = (g.ticks > mode_saved_ticks) ? (g.ticks - mode_saved_ticks) : 1000ULL;
        mode_tick_lim = g.ticks + dticks;
        mode_saved_ticks = g.ticks;
        next_stable_rst = confls + luby_unit * cdcl_core_luby(stable_luby);
        cdcl_core_backtrack_to(g, 0u);
      } else if (g.prefer_low_var == 0u && g.stable_mode != 0u && g.ticks >= mode_tick_lim) {
        g.stable_mode = 0u;
        focused_win = (focused_win < 262144u) ? (focused_win + (focused_win >> 1)) : 262144u;
        mode_confl_lim = confls + focused_win;
        mode_saved_ticks = g.ticks;
        restart_lim = confls + 4u;
        cdcl_core_backtrack_to(g, 0u);
      } else if (confls >= g.reduce_lim) {
        if (!cdcl_core_reduce_db(g, 0u, confls)) { return 0ULL; }
      } else if (g.prefer_low_var == 0u && g.stable_mode != 0u && confls >= g.rephase_lim) {
        cdcl_rephase(g, confls);
      } else if (g.stable_mode == 0u) {
        if (confls >= restart_lim && g.ema_fast * 20ULL > g.ema_slow * 23ULL) {
          cdcl_restart(g);
          restart_lim = confls + 4u * cdcl_ilog10(g.n_restarts + 9u);
        }
      } else if (confls >= next_stable_rst) {
        stable_luby = stable_luby + 1u;
        next_stable_rst = confls + luby_unit * cdcl_core_luby(stable_luby);
        if (g.prefer_low_var != 0u) {
          if (g.dec_lvl > 0u) { cdcl_core_backtrack_to(g, 0u); }
        } else {
          cdcl_restart(g);
        }
      }
    } else {
      u32 pick = cdcl_core_pick_decision(g);
      if (pick == 0u) {
        return (g.mode != 0u) ? 0ULL : 10ULL;
      }
      g.dec_lvl = g.dec_lvl + 1u;
      g.frame_dec[g.dec_lvl] = pick;
      i8 ph = (g.stable_mode != 0u && g.target_ph[pick] != static_cast<i8>(0))
                  ? g.target_ph[pick] : g.phase[pick];
      u32 dlit = (ph > static_cast<i8>(0)) ? (pick << 1) : ((pick << 1) | 1u);
      g.assign_lit(dlit, g.dec_lvl, 0u);
    }
  }
  return 0ULL;
}

} // namespace sundance::cdcl
"

/-- Callee-first topological function list of `Sundance.Src.CdclCore`. -/
def cdclCoreFns : List Fn :=
  cdcl_core_heur_fns ++ cdcl_core_watch_fns ++ cdcl_core_reduce_fns ++
  cdcl_core_analyze_fns ++ cdcl_core_ipasir_fns ++ cdcl_core_solve_fns

/-- Standalone closed module for `Sundance.Src.CdclCore` (`0` externs, `0` exits). -/
def cdclCoreModule : LeanQbe.T.Module :=
  { fns := cdclCoreFns, externs := [], exits := [] }

end -- @[expose] public section

#guard cdclCoreModule.checkAcyclic == true
#guard cdclCoreModule.externs.isEmpty
#guard cdclCoreModule.exits.isEmpty
#guard cdclCoreFns.all (fun f => f.as.length <= 6)
#guard (cdclCoreFns.map Fn.name).eraseDups.length == cdclCoreFns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function elaborated in `Sundance.Src.CdclCore` is PHOAS well-formed (`<= std3`). -/
theorem cdclCoreFns_wf : ∀ f ∈ cdclCoreFns, f.Wf :=
  let h := append_wf cdcl_core_heur_fns_wf cdcl_core_watch_fns_wf
  let h := append_wf h cdcl_core_reduce_fns_wf
  let h := append_wf h cdcl_core_analyze_fns_wf
  let h := append_wf h cdcl_core_ipasir_fns_wf
  append_wf h cdcl_core_solve_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.CdclCore
