/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.BvLower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.KissatLrat`: Single-Pass Streaming CDCL + Binary `LRAT` Solver

Fail-closed, zero-allocation, single-pass CDCL SAT solver that returns either:
- `10ULL` (SAT, with Kissat-compatible 2-stride `i8` model exposed at `KISSAT_M6_EXT_BYTES`), or
- `20ULL | (prf_len << 8)` (UNSAT, with binary `LRAT` proof streamed directly into `prf_out`), or
- `0ULL` (UNKNOWN / OOM / fuel exhausted).

Eliminates redundant `kissat_solve_bytes` + `capture_binary_lrat_fueled` double-solving in `Prop`,
`QF_BV`, and `DIMACS` proof emission while keeping `Kissat/Src/*` and `Kissat/Proofs/*` untouched.
Implements:
- Contiguous 64-bit blocking-literal + inline-binary two-watched-literal BCP (`lvals[2*v|s]`).
- `O(seen_len)` 1-UIP conflict analysis with iterative recursive self-subsuming minimization,
  reason-literal bumping, `O(n_z)` level-0 closure, and `O(n_hints log n_hints)` `LRAT` hints.
- Tick-balanced Focused (VMTF + Glucose `1.10` EMA restarts + `O(dec_lvl)` trail reuse) /
  Stable (EVSIDS binary max-heap + Luby reluctant restarts + 4-mode rephasing + target phases).
- Conflict-scheduled (`isqrt`) LBD-tiered clause DB reduction with in-place compaction.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.KissatLrat

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.BvLower

@[expose] public section

/-! ## 1. Header (`sundance_kissat_lrat.hpp`) -/

cpp0_header! "sundance_kissat_lrat.hpp" "
#ifndef SUNDANCE_KISSAT_LRAT_HPP
#define SUNDANCE_KISSAT_LRAT_HPP

#include \"sundance_bv_types.hpp\"

namespace sundance::bv {

static constexpr u64 LRAT_KISSAT_EXT_BYTES = 2304ULL;
static constexpr u64 LRAT_KISSAT_VALS_OFF  = 64ULL;
static constexpr u64 LRAT_CTX_BASE_OFF     = 2432ULL;
static constexpr u32 LRAT_DEFAULT_CONFLS   = 2000000u;

struct CdclLratCtx {
  u32 mv;
  u32 nc;
  u32 n_slots;
  u32 max_slots;
  u32 next_cid;
  u32 pool_len;
  u32 pool_cap;
  u32 w_pool_top;
  u32 w_pool_cap;
  u32 w_guard;
  u32 trail_len;
  u32 qhead;
  u32 dec_lvl;
  u32 learned_len;
  u32 learned_lbd;
  u32 vmtf_head;
  u32 vmtf_tail;
  u32 vmtf_search;
  u32 cur_stamp;
  u32 seen_len;
  u32 lvl_stamp;
  u32 heap_size;
  u32 stable_mode;
  u32 best_trail;
  u32 target_trail;
  u32 n_reduces;
  u32 reduce_lim;
  u32 n_rephased;
  u32 rephase_lim;
  u32 n_restarts;
  u32 oom;
  u32 prf_oom;
  u32 mode;
  u64 ticks;
  u64 score_inc;
  u64 ema_fast;
  u64 ema_slow;
  u64 prf_pos;
  u64 prf_cap;
  u64 parse_pos;
  u8  *prf_out;
  i8  *lvals;       // 2..(2*mv+1): 0 unassigned, 1 true, -1 false
  i8  *phase;       // 1..mv: saved polarity (+1 or -1)
  i8  *target_ph;   // 1..mv: stable-phase target polarity (0 unset, +1 or -1)
  i8  *best_ph;     // 1..mv: longest-trail best polarity (0 unset, +1 or -1)
  u8  *seen;        // 1..mv: 0 unseen, 1 seen, 2 minimized, 3 poison, 4 tentative
  u8  *res_d;       // 1..mv: 1 resolved at dec_lvl, 2 minimized
  u32 *var_lvl;     // 1..mv
  u32 *var_rsn;     // 1..mv: internal clause slot (0 = decision)
  u32 *var_pos;     // 1..mv: index in trail[]
  u32 *frame_dec;   // 1..mv: decision var at each level
  u32 *trail;       // 0..mv (internal u32 lits)
  u32 *learned;     // 0..mv (internal u32 lits)
  u32 *seen_stk;    // 0..mv
  u32 *hint_vars;   // 0..mv
  u32 *lvl_mark;    // 0..mv
  u32 *min_stk;     // 0..mv
  u32 *min_chk;     // 0..mv
  u32 *vmtf_prev;   // 1..mv
  u32 *vmtf_next;   // 1..mv
  u32 *vmtf_stamp;  // 1..mv
  u32 *heap;        // 1..mv (1-indexed binary max-heap)
  u32 *heap_pos;    // 1..mv (0 = not in heap)
  u64 *score;       // 1..mv (EVSIDS activity)
  u32 *w_off;       // 2..(2*mv+1)
  u32 *w_len;       // 2..(2*mv+1)
  u32 *w_cap;       // 2..(2*mv+1)
  u32 *cl_off;      // 1..max_slots
  u32 *cl_len;      // 1..max_slots
  u32 *cl_cid;      // 1..max_slots (permanent LRAT clause id)
  u8  *cl_lbd;      // 1..max_slots
  u8  *cl_used;     // 1..max_slots
  u64 *w_pool;      // 0..w_pool_cap
  u32 *lit_pool;    // 0..pool_cap (internal u32 lits)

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

static inline bool lrat_is_ws(u8 c) {
  return c == 32u || (c >= 9u && c <= 13u);
}

static inline u64 lrat_pack_watch(u32 ref, u32 lit, u32 is_bin) {
  return (static_cast<u64>(ref) << 32) | (static_cast<u64>(lit) << 1) |
         static_cast<u64>(is_bin);
}

void cdcl_lrat_heap_insert(CdclLratCtx & g, u32 v);
void cdcl_lrat_bump_var(CdclLratCtx & g, u32 v);
void cdcl_lrat_bump_var_half(CdclLratCtx & g, u32 v);
void cdcl_lrat_decay_scores(CdclLratCtx & g);
u32 cdcl_lrat_peek_next_var(CdclLratCtx & g);
u32 cdcl_lrat_pick_decision(CdclLratCtx & g);

optional<u64> cdcl_lrat_peek_hdr(const u8 *cnf, u64 cnf_len);
bool cdcl_lrat_parse(CdclLratCtx & g, const u8 *cnf, u64 cnf_len);
bool cdcl_lrat_watch_push(CdclLratCtx & g, u32 li, u64 w);
bool cdcl_lrat_rebuild_watches(CdclLratCtx & g);
u32 cdcl_lrat_init_watches(CdclLratCtx & g);
void cdcl_lrat_backtrack_to(CdclLratCtx & g, u32 bt_lvl);
u32 cdcl_lrat_bcp(CdclLratCtx & g);

bool cdcl_lrat_reduce_db(CdclLratCtx & g, u32 force_more, u32 confls);
bool cdcl_lrat_analyze_and_emit(CdclLratCtx & g, u32 confl_ref);
u32 cdcl_lrat_probe(CdclLratCtx & g, u64 tick_budget);

u64 sundance_cdcl_lrat_solve(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                             u8 *prf_out, u64 prf_cap_and_mode,
                             u8 *work_ptr, u64 work_cap);

} // namespace sundance::bv

#endif
"

/-! ## 2. EVSIDS Binary Max-Heap & Dual-Mode Decision Heuristics (`kissat_lrat_heur`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_heur "
#include \"sundance_kissat_lrat.hpp\"

namespace sundance::bv {

static inline void lrat_heap_sift_up(CdclLratCtx & g, u32 idx) {
  u32 v = g.heap[idx];
  u64 sv = g.score[v];
  while (idx > 1u) {
    u32 par = idx >> 1;
    u32 pv = g.heap[par];
    if (g.score[pv] >= sv) { break; }
    g.heap[idx] = pv;
    g.heap_pos[pv] = idx;
    idx = par;
  }
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
}

static inline void lrat_heap_sift_down(CdclLratCtx & g, u32 idx) {
  u32 v = g.heap[idx];
  u64 sv = g.score[v];
  u32 sz = g.heap_size;
  while (true) {
    u32 ch = idx << 1;
    if (ch > sz) { break; }
    if (ch < sz && g.score[g.heap[ch + 1u]] > g.score[g.heap[ch]]) { ch = ch + 1u; }
    u32 cv = g.heap[ch];
    if (sv >= g.score[cv]) { break; }
    g.heap[idx] = cv;
    g.heap_pos[cv] = idx;
    idx = ch;
  }
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
}

void cdcl_lrat_heap_insert(CdclLratCtx & g, u32 v) {
  if (g.heap_pos[v] != 0u) { return; }
  u32 idx = g.heap_size + 1u;
  g.heap_size = idx;
  g.heap[idx] = v;
  g.heap_pos[v] = idx;
  lrat_heap_sift_up(g, idx);
}

static inline void lrat_rescale_if_needed(CdclLratCtx & g, u64 s) {
  if (s >= (1ULL << 58)) {
    for (u32 i = 1u; i <= g.mv; i = i + 1u) { g.score[i] = g.score[i] >> 30; }
    g.score_inc = g.score_inc >> 30;
    if (g.score_inc == 0ULL) { g.score_inc = 1ULL; }
  }
}

void cdcl_lrat_bump_var(CdclLratCtx & g, u32 v) {
  g.vmtf_bump(v);
  u64 s = g.score[v] + g.score_inc;
  g.score[v] = s;
  if (g.heap_pos[v] != 0u) { lrat_heap_sift_up(g, g.heap_pos[v]); }
  lrat_rescale_if_needed(g, s);
}

void cdcl_lrat_bump_var_half(CdclLratCtx & g, u32 v) {
  u64 inc = g.score_inc >> 1;
  if (inc == 0ULL) { inc = 1ULL; }
  u64 s = g.score[v] + inc;
  g.score[v] = s;
  if (g.heap_pos[v] != 0u) { lrat_heap_sift_up(g, g.heap_pos[v]); }
  lrat_rescale_if_needed(g, s);
}

void cdcl_lrat_decay_scores(CdclLratCtx & g) {
  u64 delta = g.score_inc / 19ULL;
  if (delta == 0ULL) { delta = 1ULL; }
  g.score_inc = g.score_inc + delta;
  lrat_rescale_if_needed(g, g.score_inc);
}

u32 cdcl_lrat_peek_next_var(CdclLratCtx & g) {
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
      lrat_heap_sift_down(g, 1u);
    }
  }
  return 0u;
}

u32 cdcl_lrat_pick_decision(CdclLratCtx & g) {
  u32 pick = cdcl_lrat_peek_next_var(g);
  if (pick != 0u && g.stable_mode != 0u && g.heap_size > 0u && g.heap[1] == pick) {
    u32 last = g.heap[g.heap_size];
    g.heap_size = g.heap_size - 1u;
    g.heap_pos[pick] = 0u;
    if (g.heap_size > 0u) {
      g.heap[1] = last;
      g.heap_pos[last] = 1u;
      lrat_heap_sift_down(g, 1u);
    }
  }
  return pick;
}

} // namespace sundance::bv
"

/-! ## 3. DIMACS Parser, Contiguous Blocking-Literal 2WL & BCP (`kissat_lrat_core`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_core "
#include \"sundance_kissat_lrat.hpp\"

namespace sundance::bv {

static u64 lrat_skip_ws(const u8 *buf, u64 pos, u64 end) {
  while (pos < end) {
    u8 c = buf[pos];
    if (lrat_is_ws(c)) {
      pos = pos + 1ULL;
    } else if (c == 99u) {
      while (pos < end && buf[pos] != 10u) { pos = pos + 1ULL; }
    } else {
      break;
    }
  }
  return pos;
}

static optional<u32> lrat_rd_u32(CdclLratCtx & g, const u8 *buf, u64 end) {
  u64 p = g.parse_pos;
  if (p >= end || buf[p] < 48u || buf[p] > 57u) { return std::nullopt; }
  u64 acc = 0ULL;
  while (p < end && buf[p] >= 48u && buf[p] <= 57u) {
    acc = acc * 10ULL + static_cast<u64>(buf[p] - 48u);
    if (acc >= 268435456ULL) { return std::nullopt; }
    p = p + 1ULL;
  }
  g.parse_pos = p;
  return optional<u32>::some(static_cast<u32>(acc));
}

optional<u64> cdcl_lrat_peek_hdr(const u8 *cnf, u64 cnf_len) {
  u64 pos = lrat_skip_ws(cnf, 0ULL, cnf_len);
  if (pos + 6ULL > cnf_len || cnf[pos] != 112u) { return std::nullopt; }
  pos = pos + 1ULL;
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos + 3ULL > cnf_len || cnf[pos] != 99u || cnf[pos + 1ULL] != 110u ||
      cnf[pos + 2ULL] != 102u) {
    return std::nullopt;
  }
  pos = pos + 3ULL;
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos >= cnf_len || cnf[pos] < 48u || cnf[pos] > 57u) { return std::nullopt; }
  u64 mv = 0ULL;
  while (pos < cnf_len && cnf[pos] >= 48u && cnf[pos] <= 57u) {
    mv = mv * 10ULL + static_cast<u64>(cnf[pos] - 48u);
    if (mv > 1048576ULL) { return std::nullopt; }
    pos = pos + 1ULL;
  }
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos >= cnf_len || cnf[pos] < 48u || cnf[pos] > 57u) { return std::nullopt; }
  u64 nc = 0ULL;
  while (pos < cnf_len && cnf[pos] >= 48u && cnf[pos] <= 57u) {
    nc = nc * 10ULL + static_cast<u64>(cnf[pos] - 48u);
    if (nc > 4194304ULL) { return std::nullopt; }
    pos = pos + 1ULL;
  }
  return optional<u64>::some((mv << 32) | nc);
}

bool cdcl_lrat_parse(CdclLratCtx & g, const u8 *cnf, u64 cnf_len) {
  u64 pos = lrat_skip_ws(cnf, 0ULL, cnf_len);
  if (pos + 6ULL > cnf_len || cnf[pos] != 112u) { return false; }
  pos = pos + 1ULL;
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos + 3ULL > cnf_len || cnf[pos] != 99u || cnf[pos + 1ULL] != 110u ||
      cnf[pos + 2ULL] != 102u) {
    return false;
  }
  pos = pos + 3ULL;
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  g.parse_pos = pos;
  auto mv_opt = lrat_rd_u32(g, cnf, cnf_len);
  if (!mv_opt.has_value()) { return false; }
  g.mv = mv_opt.value_unchecked();
  pos = g.parse_pos;
  while (pos < cnf_len && lrat_is_ws(cnf[pos])) { pos = pos + 1ULL; }
  g.parse_pos = pos;
  auto nc_opt = lrat_rd_u32(g, cnf, cnf_len);
  if (!nc_opt.has_value()) { return false; }
  g.nc = nc_opt.value_unchecked();
  pos = g.parse_pos;
  if (g.nc + 2u >= g.max_slots) { return false; }
  g.pool_len = 0u;
  for (u32 cid = 1u; cid <= g.nc; cid = cid + 1u) {
    u32 start = g.pool_len;
    while (true) {
      pos = lrat_skip_ws(cnf, pos, cnf_len);
      if (pos >= cnf_len) { return false; }
      u32 neg = 0u;
      if (cnf[pos] == 45u) {
        neg = 1u;
        pos = pos + 1ULL;
      }
      g.parse_pos = pos;
      auto v_opt = lrat_rd_u32(g, cnf, cnf_len);
      if (!v_opt.has_value()) { return false; }
      u32 v = v_opt.value_unchecked();
      pos = g.parse_pos;
      if (v == 0u) {
        if (neg != 0u) { return false; }
        break;
      }
      if (v > g.mv || g.pool_len >= g.pool_cap) { return false; }
      g.lit_pool[g.pool_len] = (v << 1) | neg;
      g.pool_len = g.pool_len + 1u;
    }
    g.cl_off[cid] = start;
    g.cl_len[cid] = g.pool_len - start;
    g.cl_cid[cid] = cid;
    g.cl_lbd[cid] = 0u;
    g.cl_used[cid] = 0u;
  }
  g.n_slots = g.nc;
  g.next_cid = g.nc + 1u;
  return true;
}

bool cdcl_lrat_watch_push(CdclLratCtx & g, u32 li, u64 w) {
  u32 len = g.w_len[li];
  u32 cap = g.w_cap[li];
  if (len == cap) {
    u32 ncap = (cap == 0u) ? 4u : (cap << 1);
    if (ncap < cap || static_cast<u64>(g.w_pool_top) + static_cast<u64>(ncap) >
                          static_cast<u64>(g.w_pool_cap)) {
      g.oom = 1u;
      return false;
    }
    u32 noff = g.w_pool_top;
    u32 ooff = g.w_off[li];
    for (u32 i = 0u; i < len; i = i + 1u) {
      g.w_pool[noff + i] = g.w_pool[ooff + i];
    }
    g.w_off[li] = noff;
    g.w_cap[li] = ncap;
    g.w_pool_top = noff + ncap;
  }
  g.w_pool[g.w_off[li] + len] = w;
  g.w_len[li] = len + 1u;
  return true;
}

static inline bool lrat_cl_root_sat(CdclLratCtx const & g, u32 ref) {
  if (g.dec_lvl != 0u) { return false; }
  u32 off = g.cl_off[ref];
  u32 len = g.cl_len[ref];
  for (u32 k = 0u; k < len; k = k + 1u) {
    if (g.lvals[g.lit_pool[off + k]] > static_cast<i8>(0)) { return true; }
  }
  return false;
}

bool cdcl_lrat_rebuild_watches(CdclLratCtx & g) {
  u32 wlim = (g.mv << 1) + 2u;
  for (u32 li = 0u; li <= wlim; li = li + 1u) { g.w_len[li] = 0u; }
  u64 tot_w = 0ULL;
  for (u32 ref = 1u; ref <= g.n_slots; ref = ref + 1u) {
    if (g.cl_len[ref] >= 2u && !lrat_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      g.w_len[g.lit_pool[off]] = g.w_len[g.lit_pool[off]] + 1u;
      g.w_len[g.lit_pool[off + 1u]] = g.w_len[g.lit_pool[off + 1u]] + 1u;
      tot_w = tot_w + 2ULL;
    }
  }
  if (tot_w > static_cast<u64>(g.w_pool_cap)) { g.oom = 1u; return false; }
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
    if (g.cl_len[ref] == 2u && !lrat_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      u32 a = g.lit_pool[off];
      u32 b = g.lit_pool[off + 1u];
      g.w_pool[g.w_off[a] + g.w_len[a]] = lrat_pack_watch(ref, b, 1u);
      g.w_len[a] = g.w_len[a] + 1u;
      g.w_pool[g.w_off[b] + g.w_len[b]] = lrat_pack_watch(ref, a, 1u);
      g.w_len[b] = g.w_len[b] + 1u;
    }
  }
  for (u32 ref = 1u; ref <= g.n_slots; ref = ref + 1u) {
    if (g.cl_len[ref] >= 3u && !lrat_cl_root_sat(g, ref)) {
      u32 off = g.cl_off[ref];
      u32 a = g.lit_pool[off];
      u32 b = g.lit_pool[off + 1u];
      g.w_pool[g.w_off[a] + g.w_len[a]] = lrat_pack_watch(ref, b, 0u);
      g.w_len[a] = g.w_len[a] + 1u;
      g.w_pool[g.w_off[b] + g.w_len[b]] = lrat_pack_watch(ref, a, 0u);
      g.w_len[b] = g.w_len[b] + 1u;
    }
  }
  return true;
}

u32 cdcl_lrat_init_watches(CdclLratCtx & g) {
  u32 wlim = (g.mv << 1) + 2u;
  for (u32 i = 0u; i <= wlim; i = i + 1u) { g.lvals[i] = static_cast<i8>(0); }
  for (u32 v = 0u; v <= g.mv; v = v + 1u) {
    g.phase[v] = static_cast<i8>(-1);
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
  if (!cdcl_lrat_rebuild_watches(g)) { g.oom = 1u; }
  return 0u;
}

void cdcl_lrat_backtrack_to(CdclLratCtx & g, u32 bt_lvl) {
  while (g.trail_len > 0u) {
    u32 top_lit = g.trail[g.trail_len - 1u];
    u32 tv = top_lit >> 1;
    if (g.var_lvl[tv] <= bt_lvl) { break; }
    g.lvals[top_lit] = static_cast<i8>(0);
    g.lvals[top_lit ^ 1u] = static_cast<i8>(0);
    g.var_lvl[tv] = 0u;
    g.var_rsn[tv] = 0u;
    if (g.vmtf_search == 0u || g.vmtf_stamp[tv] > g.vmtf_stamp[g.vmtf_search]) {
      g.vmtf_search = tv;
    }
    if (g.heap_pos[tv] == 0u) { cdcl_lrat_heap_insert(g, tv); }
    g.trail_len = g.trail_len - 1u;
  }
  g.qhead = g.trail_len;
  g.dec_lvl = bt_lvl;
}

u32 cdcl_lrat_bcp(CdclLratCtx & g) {
  while (g.qhead < g.trail_len) {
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
        g.w_pool[dst] = lrat_pack_watch(ref, other, 0u);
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
          cdcl_lrat_watch_push(g, cand, lrat_pack_watch(ref, other, 0u));
          moved = true;
          break;
        }
      }
      if (!moved) {
        g.w_pool[dst] = lrat_pack_watch(ref, other, 0u);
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

} // namespace sundance::bv
"

/-! ## 4a. Conflict-Scheduled LBD Clause DB Reduction (`kissat_lrat_reduce`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_reduce "
#include \"sundance_kissat_lrat.hpp\"

namespace sundance::bv {

static u32 lrat_isqrt_u64(u64 x) {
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

// LBD-tiered clause DB reduction at dec_lvl == 0 with in-place compaction & watch rebuild.
bool cdcl_lrat_reduce_db(CdclLratCtx & g, u32 force_more, u32 confls) {
  if (g.dec_lvl != 0u) { cdcl_lrat_backtrack_to(g, 0u); }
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
    g.cl_used[ref] = g.cl_used[ref] & 127u;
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
  u32 delta = lrat_isqrt_u64(static_cast<u64>(g.n_reduces) * 1500000ULL);
  if (delta < 500u) { delta = 500u; }
  g.reduce_lim = confls + delta;
  return cdcl_lrat_rebuild_watches(g);
}

} // namespace sundance::bv
"

/-! ## 4b. 1-UIP Analysis, Recursive Minimization, Probing & `LRAT` Hints (`kissat_lrat_analyze`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_analyze "
#include \"sundance_kissat_lrat.hpp\"

namespace sundance::bv {

static inline void lrat_bump_clause(CdclLratCtx & g, u32 ref) {
  if (ref <= g.nc || g.cl_len[ref] <= 2u) { return; }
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

static bool lrat_lit_redundant(CdclLratCtx & g, u32 root_v, u32 lvl_st) {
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

static void lrat_sort_hints_by_pos(CdclLratCtx & g, u32 n) {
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

static bool lrat_emit_empty_clause(CdclLratCtx & g, u32 confl_ref) {
  g.clear_seen();
  u32 coff = g.cl_off[confl_ref];
  u32 clen = g.cl_len[confl_ref];
  for (u32 k = 0u; k < clen; k = k + 1u) {
    g.mark_seen(g.lit_pool[coff + k] >> 1);
  }
  for (u32 i = 0u; i < g.seen_len; i = i + 1u) {
    u32 v = g.seen_stk[i];
    u32 rsn = g.var_rsn[v];
    if (rsn != 0u) {
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        g.mark_seen(g.lit_pool[roff + j] >> 1);
      }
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
  lrat_sort_hints_by_pos(g, n_hints);
  g.emit_byte(97u); // 'a'
  g.emit_leb128(static_cast<u64>(g.next_cid) << 1);
  g.emit_byte(0u);
  for (u32 i = 0u; i < n_hints; i = i + 1u) {
    u32 rsn = g.var_rsn[g.hint_vars[i]];
    g.emit_leb128(static_cast<u64>(g.cl_cid[rsn]) << 1);
  }
  g.emit_leb128(static_cast<u64>(g.cl_cid[confl_ref]) << 1);
  g.emit_byte(0u);
  g.next_cid = g.next_cid + 1u;
  g.clear_seen();
  return g.oom == 0u && g.prf_oom == 0u;
}

bool cdcl_lrat_analyze_and_emit(CdclLratCtx & g, u32 confl_ref) {
  if (g.dec_lvl == 0u) { return lrat_emit_empty_clause(g, confl_ref); }
  g.clear_seen();
  lrat_bump_clause(g, confl_ref);
  u32 open_d = 0u;
  u32 n_cand = 0u;
  u32 coff = g.cl_off[confl_ref];
  u32 clen = g.cl_len[confl_ref];
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = g.lit_pool[coff + k] >> 1;
    if (g.seen[v] == 0u) {
      g.mark_seen(v);
      cdcl_lrat_bump_var(g, v);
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
      lrat_bump_clause(g, rsn);
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        u32 qv = g.lit_pool[roff + j] >> 1;
        if (g.seen[qv] == 0u) {
          g.mark_seen(qv);
          cdcl_lrat_bump_var(g, qv);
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
    if (lrat_lit_redundant(g, v, cand_st)) { continue; }
    u32 lv = g.var_lvl[v];
    g.learned[out_len] = g.trail[g.var_pos[v]] ^ 1u;
    if (lv > bt_lvl) {
      bt_lvl = lv;
      bt_idx = out_len;
    }
    out_len = out_len + 1u;
  }
  g.learned_len = out_len;
  // Kissat-style reason-literal bumping for surviving learned literals.
  u32 b_lim = (out_len < 16u) ? out_len : 16u;
  for (u32 j = 1u; j < b_lim; j = j + 1u) {
    u32 rsn = g.var_rsn[g.learned[j] >> 1];
    if (rsn != 0u && g.cl_len[rsn] <= 8u) {
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 k = 0u; k < rlen; k = k + 1u) {
        u32 qv = g.lit_pool[roff + k] >> 1;
        if (g.seen[qv] == 0u && g.var_lvl[qv] > 0u) { cdcl_lrat_bump_var_half(g, qv); }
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
  lrat_sort_hints_by_pos(g, n_hints);
  if (g.next_cid >= 134217720u || g.n_slots + 1u >= g.max_slots ||
      static_cast<u64>(g.pool_len) + static_cast<u64>(out_len) >
          static_cast<u64>(g.pool_cap)) {
    g.clear_seen();
    return false;
  }
  u32 new_cid = g.next_cid;
  g.next_cid = new_cid + 1u;
  g.emit_byte(97u); // 'a'
  g.emit_leb128(static_cast<u64>(new_cid) << 1);
  for (u32 j = 0u; j < out_len; j = j + 1u) {
    g.emit_leb128(static_cast<u64>(g.learned[j]));
  }
  g.emit_byte(0u);
  for (u32 i = 0u; i < n_hints; i = i + 1u) {
    u32 rsn = g.var_rsn[g.hint_vars[i]];
    g.emit_leb128(static_cast<u64>(g.cl_cid[rsn]) << 1);
  }
  g.emit_leb128(static_cast<u64>(g.cl_cid[confl_ref]) << 1);
  g.emit_byte(0u);
  if (g.oom != 0u) {
    g.clear_seen();
    return false;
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
    cdcl_lrat_watch_push(g, g.lit_pool[loff],
                         lrat_pack_watch(new_ref, g.lit_pool[loff + 1u], is_bin));
    cdcl_lrat_watch_push(g, g.lit_pool[loff + 1u],
                         lrat_pack_watch(new_ref, g.lit_pool[loff], is_bin));
  }
  cdcl_lrat_backtrack_to(g, bt_lvl);
  g.assign_lit(uip_lit ^ 1u, bt_lvl, new_ref);
  cdcl_lrat_decay_scores(g);
  g.clear_seen();
  return g.oom == 0u;
}

// Bounded LRAT-proven failed-literal probing at dec_lvl == 0.
// Returns 0 = ok, 1 = UNSAT proved (empty clause emitted), 2 = OOM.
u32 cdcl_lrat_probe(CdclLratCtx & g, u64 tick_budget) {
  if (g.dec_lvl != 0u) { cdcl_lrat_backtrack_to(g, 0u); }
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
          if (!cdcl_lrat_rebuild_watches(g)) { return 2u; }
        }
        g.dec_lvl = 1u;
        g.frame_dec[1] = v;
        g.assign_lit(lit, 1u, 0u);
        u32 confl = cdcl_lrat_bcp(g);
        if (g.oom != 0u) { return 2u; }
        if (confl != 0u) {
          if (!cdcl_lrat_analyze_and_emit(g, confl)) { return 2u; }
          found_unit = 1u;
          u32 c0 = cdcl_lrat_bcp(g);
          if (g.oom != 0u) { return 2u; }
          if (c0 != 0u) {
            if (!cdcl_lrat_analyze_and_emit(g, c0)) { return 2u; }
            return 1u;
          }
          break;
        }
        cdcl_lrat_backtrack_to(g, 0u);
      }
    }
    if (found_unit == 0u) { break; }
  }
  return 0u;
}

} // namespace sundance::bv
"

/-! ## 5. Single-Pass Dual-Mode Solver Entrypoints (`kissat_lrat_solve`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_solve "
#include \"sundance_kissat_lrat.hpp\"

namespace sundance::bv {

static u32 cdcl_lrat_luby(u32 i) {
  u32 k = 1u;
  while (k < (1u << 30) && (k << 1) - 1u < i) { k = k << 1; }
  while (i != (k << 1) - 1u) {
    if (i >= k) { i = i - (k - 1u); }
    k = k >> 1;
  }
  return k;
}

static u32 cdcl_lrat_ilog10(u32 x) {
  u32 r = 1u;
  while (x >= 10u) { x = x / 10u; r = r + 1u; }
  return r;
}

static void cdcl_lrat_export_sat(u8 *wbase, CdclLratCtx const & g) {
  write_u64_le(wbase, 0ULL, 0ULL);
  u8 *kh = wbase + LRAT_KISSAT_EXT_BYTES;
  write_u64_le(kh, 0ULL, static_cast<u64>(g.mv));
  write_u64_le(kh, LRAT_KISSAT_VALS_OFF, reinterpret_cast<u64>(g.lvals + 2));
}

static bool cdcl_lrat_carve_ws(CdclLratCtx *g, u8 *wbase, u64 avail, u32 hdr_mv, u32 hdr_nc) {
  u64 off = LRAT_CTX_BASE_OFF + align8_u64(static_cast<u64>(sizeof(CdclLratCtx)));
  u64 nv1 = static_cast<u64>(hdr_mv + 2u);
  u64 b_lv  = align8_u64(nv1 * 2ULL);
  u64 b_i8  = align8_u64(nv1);
  u64 b_u32 = align8_u64(nv1 * 4ULL);
  u64 b_u64 = align8_u64(nv1 * 8ULL);
  u64 b_w32 = align8_u64(nv1 * 8ULL);
  u64 vfixed = off + b_lv + 5ULL * b_i8 + 16ULL * b_u32 + b_u64 + 3ULL * b_w32;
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
  u64 c_u32 = align8_u64(static_cast<u64>(max_s + 2u) * 4ULL);
  u64 c_u8  = align8_u64(static_cast<u64>(max_s + 2u));
  u64 c_tot = 3ULL * c_u32 + 2ULL * c_u8;
  if (rem <= c_tot + 2048ULL) { return false; }
  u64 pool_rem = rem - c_tot;
  u64 w_bytes = align8_u64((pool_rem * 9ULL) / 20ULL);
  u64 min_w_bytes = align8_u64(static_cast<u64>(max_s + 4u) * 4ULL);
  if (w_bytes < min_w_bytes) { w_bytes = min_w_bytes; }
  if (w_bytes + 1024ULL >= pool_rem) { return false; }
  u64 l_bytes = pool_rem - w_bytes;

  g->lvals      = reinterpret_cast<i8 *>(wbase + off);  off = off + b_lv;
  g->phase      = reinterpret_cast<i8 *>(wbase + off);  off = off + b_i8;
  g->target_ph  = reinterpret_cast<i8 *>(wbase + off);  off = off + b_i8;
  g->best_ph    = reinterpret_cast<i8 *>(wbase + off);  off = off + b_i8;
  g->seen       = wbase + off;                          off = off + b_i8;
  g->res_d      = wbase + off;                          off = off + b_i8;
  g->var_lvl    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->var_rsn    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->var_pos    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->frame_dec  = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->trail      = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->learned    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->seen_stk   = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->hint_vars  = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->lvl_mark   = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->min_stk    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->min_chk    = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->vmtf_prev  = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->vmtf_next  = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->vmtf_stamp = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->heap       = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->heap_pos   = reinterpret_cast<u32 *>(wbase + off); off = off + b_u32;
  g->score      = reinterpret_cast<u64 *>(wbase + off); off = off + b_u64;
  g->w_off      = reinterpret_cast<u32 *>(wbase + off); off = off + b_w32;
  g->w_len      = reinterpret_cast<u32 *>(wbase + off); off = off + b_w32;
  g->w_cap      = reinterpret_cast<u32 *>(wbase + off); off = off + b_w32;
  g->cl_off     = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32;
  g->cl_len     = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32;
  g->cl_cid     = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32;
  g->cl_lbd     = wbase + off;                          off = off + c_u8;
  g->cl_used    = wbase + off;                          off = off + c_u8;
  g->w_pool     = reinterpret_cast<u64 *>(wbase + off); off = off + w_bytes;
  g->lit_pool   = reinterpret_cast<u32 *>(wbase + off);
  g->max_slots  = max_s;
  g->w_pool_cap = static_cast<u32>(w_bytes >> 3);
  g->w_guard    = (g->w_pool_cap >> 3);
  if (g->w_guard < 1024u) { g->w_guard = 1024u; }
  g->pool_cap   = static_cast<u32>(l_bytes >> 2);
  return true;
}

static void cdcl_lrat_restart(CdclLratCtx & g) {
  if (g.dec_lvl == 0u) { return; }
  g.n_restarts = g.n_restarts + 1u;
  u32 nv = cdcl_lrat_peek_next_var(g);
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
  if (reuse < g.dec_lvl) { cdcl_lrat_backtrack_to(g, reuse); }
}

static void cdcl_lrat_rephase(CdclLratCtx & g, u32 confls) {
  if (g.dec_lvl > 0u) { cdcl_lrat_backtrack_to(g, 0u); }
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

u64 sundance_cdcl_lrat_solve(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                             u8 *prf_out, u64 prf_cap_and_mode,
                             u8 *work_ptr, u64 work_cap) {
  if (cnf_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 cnf_len = cnf_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(cnf_len_and_fuel >> 32);
  u32 max_confls = (f32 == 0u) ? LRAT_DEFAULT_CONFLS : f32;
  u64 prf_cap = prf_cap_and_mode & 0xFFFFFFFFULL;
  u32 mode = static_cast<u32>(prf_cap_and_mode >> 32);
  auto hdr_opt = cdcl_lrat_peek_hdr(cnf_ptr, cnf_len);
  if (!hdr_opt.has_value()) { return 0ULL; }
  u32 hdr_mv = static_cast<u32>(hdr_opt.value_unchecked() >> 32);
  u32 hdr_nc = static_cast<u32>(hdr_opt.value_unchecked() & 0xFFFFFFFFULL);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + LRAT_CTX_BASE_OFF + 4096ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  CdclLratCtx *g = reinterpret_cast<CdclLratCtx *>(wbase + LRAT_CTX_BASE_OFF);
  if (!cdcl_lrat_carve_ws(g, wbase, avail, hdr_mv, hdr_nc)) { return 0ULL; }
  g->prf_out = prf_out;
  g->prf_pos = 0ULL;
  g->prf_cap = prf_cap;
  g->oom = 0u;
  g->prf_oom = 0u;
  g->mode = mode;
  g->ticks = 0ULL;
  g->score_inc = 1024ULL;
  g->ema_fast = 0ULL;
  g->ema_slow = 0ULL;
  g->stable_mode = 0u;
  g->best_trail = 0u;
  g->target_trail = 0u;
  g->n_reduces = 0u;
  g->reduce_lim = 2000u;
  g->n_rephased = 0u;
  g->rephase_lim = 1000u;
  g->n_restarts = 0u;
  if (!cdcl_lrat_parse(*g, cnf_ptr, cnf_len) || g->mv != hdr_mv || g->nc != hdr_nc) {
    return 0ULL;
  }
  u32 init_confl = cdcl_lrat_init_watches(*g);
  if (g->oom != 0u) { return 0ULL; }
  if (init_confl != 0u) {
    if (!cdcl_lrat_analyze_and_emit(*g, init_confl)) { return 0ULL; }
    return 20ULL | (g->prf_pos << 8);
  }
  u32 init_bcp = cdcl_lrat_bcp(*g);
  if (g->oom != 0u) { return 0ULL; }
  if (init_bcp != 0u) {
    if (!cdcl_lrat_analyze_and_emit(*g, init_bcp)) { return 0ULL; }
    return 20ULL | (g->prf_pos << 8);
  }
  if (g->mv >= 64u && max_confls >= 256u) {
    u32 pr = cdcl_lrat_probe(*g, 500000ULL);
    if (pr == 1u) { return 20ULL | (g->prf_pos << 8); }
    if (pr == 2u) { return 0ULL; }
  }
  u32 confls = 0u;
  u32 restart_lim = 8u;
  u32 stable_luby = 1u;
  u32 next_stable_rst = 1024u;
  u32 focused_win = 1500u;
  u32 mode_confl_lim = focused_win;
  u64 mode_saved_ticks = g->ticks;
  u64 mode_tick_lim = 0ULL;
  u32 probe_done = 0u;
  while (confls < max_confls) {
    if (g->w_pool_top + g->w_guard >= g->w_pool_cap) {
      if (!cdcl_lrat_rebuild_watches(*g)) { return 0ULL; }
    }
    u32 confl = cdcl_lrat_bcp(*g);
    if (g->oom != 0u) { return 0ULL; }
    if (confl != 0u) {
      confls = confls + 1u;
      if (g->best_trail == 0u || g->trail_len > g->best_trail + 16u) {
        g->best_trail = g->trail_len;
        for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
          u32 tl = g->trail[t];
          g->best_ph[tl >> 1] = ((tl & 1u) == 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
        }
      }
      if (g->stable_mode != 0u && (g->target_trail == 0u || g->trail_len > g->target_trail + 8u)) {
        g->target_trail = g->trail_len;
        for (u32 t = 0u; t < g->trail_len; t = t + 1u) {
          u32 tl = g->trail[t];
          g->target_ph[tl >> 1] = ((tl & 1u) == 0u) ? static_cast<i8>(1) : static_cast<i8>(-1);
        }
      }
      bool was_lvl0 = (g->dec_lvl == 0u);
      if (!was_lvl0 && (g->n_slots + 4u >= g->max_slots ||
          static_cast<u64>(g->pool_len) + static_cast<u64>(g->mv) + 16ULL >
              static_cast<u64>(g->pool_cap))) {
        if (!cdcl_lrat_reduce_db(*g, 1u, confls)) { return 0ULL; }
        if (g->n_slots + 2u >= g->max_slots ||
            static_cast<u64>(g->pool_len) + static_cast<u64>(g->mv) + 8ULL >
                static_cast<u64>(g->pool_cap)) {
          return 0ULL;
        }
        continue;
      }
      if (!cdcl_lrat_analyze_and_emit(*g, confl)) { return 0ULL; }
      if (was_lvl0) { return 20ULL | (g->prf_pos << 8); }
      u64 lbd_fp = static_cast<u64>(g->learned_lbd) << 20;
      if (confls == 1u) {
        g->ema_fast = lbd_fp;
        g->ema_slow = lbd_fp;
      } else {
        u32 fsh = (confls < 32u) ? 2u : 5u;
        u32 ssh = (confls < 64u) ? 4u : ((confls < 1024u) ? 8u : 15u);
        if (lbd_fp >= g->ema_fast) { g->ema_fast = g->ema_fast + ((lbd_fp - g->ema_fast) >> fsh); }
        else { g->ema_fast = g->ema_fast - ((g->ema_fast - lbd_fp) >> fsh); }
        if (lbd_fp >= g->ema_slow) { g->ema_slow = g->ema_slow + ((lbd_fp - g->ema_slow) >> ssh); }
        else { g->ema_slow = g->ema_slow - ((g->ema_slow - lbd_fp) >> ssh); }
      }
      if (probe_done == 0u && confls >= 3000u && g->mv >= 64u) {
        probe_done = 1u;
        u32 pr = cdcl_lrat_probe(*g, 2000000ULL);
        if (pr == 1u) { return 20ULL | (g->prf_pos << 8); }
        if (pr == 2u) { return 0ULL; }
      } else if (g->stable_mode == 0u && confls >= mode_confl_lim) {
        g->stable_mode = 1u;
        u64 dticks = (g->ticks > mode_saved_ticks) ? (g->ticks - mode_saved_ticks) : 1000ULL;
        mode_tick_lim = g->ticks + dticks;
        mode_saved_ticks = g->ticks;
        next_stable_rst = confls + 1024u * cdcl_lrat_luby(stable_luby);
        cdcl_lrat_backtrack_to(*g, 0u);
      } else if (g->stable_mode != 0u && g->ticks >= mode_tick_lim) {
        g->stable_mode = 0u;
        focused_win = (focused_win < 262144u) ? (focused_win + (focused_win >> 1)) : 262144u;
        mode_confl_lim = confls + focused_win;
        mode_saved_ticks = g->ticks;
        restart_lim = confls + 4u;
        cdcl_lrat_backtrack_to(*g, 0u);
      } else if (confls >= g->reduce_lim) {
        if (!cdcl_lrat_reduce_db(*g, 0u, confls)) { return 0ULL; }
      } else if (g->stable_mode != 0u && confls >= g->rephase_lim) {
        cdcl_lrat_rephase(*g, confls);
      } else if (g->stable_mode == 0u) {
        if (confls >= restart_lim && g->ema_fast * 20ULL > g->ema_slow * 23ULL) {
          cdcl_lrat_restart(*g);
          restart_lim = confls + 4u * cdcl_lrat_ilog10(g->n_restarts + 9u);
        }
      } else if (confls >= next_stable_rst) {
        stable_luby = stable_luby + 1u;
        next_stable_rst = confls + 1024u * cdcl_lrat_luby(stable_luby);
        cdcl_lrat_restart(*g);
      }
    } else {
      u32 pick = cdcl_lrat_pick_decision(*g);
      if (pick == 0u) {
        if (mode != 0u) { return 0ULL; }
        cdcl_lrat_export_sat(wbase, *g);
        return 10ULL;
      }
      g->dec_lvl = g->dec_lvl + 1u;
      g->frame_dec[g->dec_lvl] = pick;
      i8 ph = (g->stable_mode != 0u && g->target_ph[pick] != static_cast<i8>(0))
                  ? g->target_ph[pick] : g->phase[pick];
      u32 dlit = (ph > static_cast<i8>(0)) ? (pick << 1) : ((pick << 1) | 1u);
      g->assign_lit(dlit, g->dec_lvl, 0u);
    }
  }
  return 0ULL;
}

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap) {
  if (cnf_len > 0xFFFFFFFFULL) { return 0ULL; }
  u64 prf_cap = prf_cap_and_fuel & 0xFFFFFFFFULL;
  u64 f32 = prf_cap_and_fuel >> 32;
  u64 res = sundance_cdcl_lrat_solve(
      cnf_ptr, cnf_len | (f32 << 32), prf_out, prf_cap | (1ULL << 32),
      work_ptr, work_cap);
  return ((res & 0xFFULL) == 20ULL) ? (res >> 8) : 0ULL;
}

u64 capture_binary_lrat(const u8 *cnf_ptr, u64 cnf_len,
                        u8 *prf_out, u64 prf_cap,
                        u8 *work_ptr, u64 work_cap) {
  if (prf_cap > 0xFFFFFFFFULL) { prf_cap = 0xFFFFFFFFULL; }
  return capture_binary_lrat_fueled(cnf_ptr, cnf_len, prf_out, prf_cap, work_ptr, work_cap);
}

} // namespace sundance::bv
"

/-- Callee-first topological function list of `Sundance.Src.KissatLrat`. -/
def kissatLratFns : List Fn :=
  kissat_lrat_heur_fns ++ kissat_lrat_core_fns ++
  kissat_lrat_reduce_fns ++ kissat_lrat_analyze_fns ++ kissat_lrat_solve_fns

end -- @[expose] public section

#guard kissatLratFns.all (fun f => f.as.length <= 6)
#guard (kissatLratFns.map Fn.name).eraseDups.length == kissatLratFns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function elaborated in `Sundance.Src.KissatLrat` is PHOAS well-formed (`<= std3`). -/
theorem kissatLratFns_wf : ∀ f ∈ kissatLratFns, f.Wf :=
  let h := append_wf kissat_lrat_heur_fns_wf kissat_lrat_core_fns_wf
  let h := append_wf h kissat_lrat_reduce_fns_wf
  let h := append_wf h kissat_lrat_analyze_fns_wf
  append_wf h kissat_lrat_solve_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.KissatLrat
