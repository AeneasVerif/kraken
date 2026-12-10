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
# `Sundance.Src.KissatBridgeBase`: `LRAT` Capture, `QF_BV` Guard & Prop `subLrat` Closure

Shared `sundance_kissat_bridge.hpp` header, iterative 1-UIP binary `LRAT` prover
(`kissat_lrat_cap`), `QF_BV` routing guard & `BVP1(64)` `vmap` extractor (`kissat_bv_guard`),
and propositional `Tseitin + Kissat + LRAT -> subLrat` closure (`kissat_prop_close`,
`kissat_prop_entry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.KissatBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.BvLower

@[expose] public section

/-! ## 1. Internal `LRAT` Capture & `Kissat` Model Header (`sundance_kissat_bridge.hpp`) -/

cpp0_header! "sundance_kissat_bridge.hpp" "
#ifndef SUNDANCE_KISSAT_BRIDGE_HPP
#define SUNDANCE_KISSAT_BRIDGE_HPP

#include \"sundance_bv_types.hpp\"

namespace sundance::bv {

static constexpr u64 BV_TRIVIAL_SAT_SENTINEL = 0x4256545249565341ULL;
static constexpr u64 KB_BV_HDR_BYTES         = 128ULL;
static constexpr u64 KISSAT_M6_EXT_BYTES     = 2304ULL;
static constexpr u64 KISSAT_VALUES_OFF       = 64ULL;
static constexpr u64 DEFAULT_SOLVE_FUEL      = 4000000ULL;
static constexpr u32 SCPR_RES_MAGIC          = 0x52504353u; // \"SCPR\" LE

struct KbBvHdr {
  u64 work_base;
  u64 work_end;
  u64 prog_ptr;
  u64 aig_ptr;
  u64 ht_ptr;
  u64 atom_base_ptr;
  u64 slice_off_ptr;
  u64 lits_ptr;
  u64 marks_ptr;
  u64 dimacs_start;
  u32 n_vars;
  u32 n_nodes;
  u32 n_cwords;
  u32 root_node;
  u32 num_atoms;
  u32 aig_len;
  u32 aig_cap;
  u32 ht_mask;
  u32 lits_len;
  u32 lits_cap;
  u32 oom;
  u32 dimacs_len;
};

static_assert(sizeof(KbBvHdr) == 128, \"KbBvHdr must match 128-byte Bitblast BVHdr\");

static constexpr u32 NOP_STR_LIT             = 0x0007u;
static constexpr u32 NOP_FORALL              = 0x00A0u;
static constexpr u32 NOP_EXISTS              = 0x00A1u;
static constexpr u32 NOP_DT_TESTER           = 0x00A3u;

static constexpr u32 STEP_OP_AND_ELIM        = 0x0021u;
static constexpr u32 STEP_OP_CNF_AND_POS     = 0x0040u;
static constexpr u32 STEP_OP_CNF_IMP_POS     = 0x0044u;
static constexpr u32 STEP_OP_CNF_IMP_NEG1    = 0x0045u;
static constexpr u32 STEP_OP_CNF_IMP_NEG2    = 0x0046u;
static constexpr u32 STEP_OP_CNF_ITE_NEG3    = 0x0054u;

struct PropCloseWs {
  NodeRec *nodes;
  u32 *pool;
  u32 *lit_map_tid, *tid_to_var, *in_fact_tid, *in_fact_step;
  u32 *step_words, *step_off, *step_dep, *cl_off, *cl_len, *cl_step, *tmp_args;
  i32 *cl_lits, *tmp_cl;
  u32 n_nodes, cap_nodes, n_pool, cap_pool, n_vars, cap_vars, cap_tid_map;
  u32 n_steps, cap_steps, n_step_words, cap_step_words;
  u32 n_clauses, cap_clauses, n_cl_lits, cap_cl_lits, cap_tmp_cl;
  u32 n_alias_added, cur_step_dep, cur_cl_step;
  u32 bool_sid, false_tid, has_false_fact, oom;
};

struct LratCapCtx {
  u32 mv;
  u32 nc;
  u32 next_cid;
  u32 max_clauses;
  u32 pool_len;
  u32 pool_cap;
  u32 trail_len;
  u32 qhead;
  u32 dec_lvl;
  u32 learned_len;
  u32 vmtf_head;
  u32 vmtf_tail;
  u32 vmtf_search;
  u32 cur_stamp;
  u32 seen_len;
  u32 *cl_off;
  u32 *cl_len;
  i32 *lit_pool;
  u32 *w_head;
  u32 *w_next;
  u32 *vmtf_prev;
  u32 *vmtf_next;
  u32 *vmtf_stamp;
  u32 *seen_stk;
  i8  *vals;       // 1..mv: 0 unassigned, 1 true, -1 false
  i8  *phase;      // 1..mv: saved polarity (+1 or -1)
  u32 *var_lvl;    // 1..mv
  u32 *var_rsn;    // 1..mv: 0 decision, >0 clause id
  u8  *seen;       // 1..mv
  u8  *res_d;      // 1..mv: 1 resolved at dec_lvl, 2 minimized
  i32 *trail;      // 0..mv
  i32 *learned;    // 0..mv
  u8  *prf_out;
  u64 prf_pos;
  u64 prf_cap;
  u64 parse_pos;
  u32 oom;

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
    if (oom != 0u || prf_pos >= prf_cap) { oom = 1u; return; }
    prf_out[prf_pos] = b;
    prf_pos = prf_pos + 1ULL;
  }

  inline void emit_leb128(u64 v) {
    if (oom != 0u) { return; }
    while (v >= 128ULL) {
      emit_byte(static_cast<u8>((v & 127ULL) | 128ULL));
      v = v >> 7;
    }
    emit_byte(static_cast<u8>(v));
  }

  inline void emit_lit_leb(i32 lit) {
    if (lit > 0) {
      emit_leb128(static_cast<u64>(static_cast<u32>(lit)) << 1);
    } else {
      u64 uv = static_cast<u64>(static_cast<u32>(-lit));
      emit_leb128((uv << 1) | 1ULL);
    }
  }

  inline i8 lit_val(i32 lit) const {
    u32 v = static_cast<u32>((lit > 0) ? lit : -lit);
    i8 vv = vals[v];
    return (lit > 0) ? vv : static_cast<i8>(-vv);
  }

  inline void assign_lit(i32 lit, u32 lvl, u32 rsn) {
    u32 v = static_cast<u32>((lit > 0) ? lit : -lit);
    i8 s = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    vals[v] = s;
    phase[v] = s;
    var_lvl[v] = lvl;
    var_rsn[v] = rsn;
    trail[trail_len] = lit;
    trail_len = trail_len + 1u;
  }

  inline void watch_add(i32 lit, u32 node) {
    u32 li = (lit > 0) ? (static_cast<u32>(lit) << 1)
                       : ((static_cast<u32>(-lit) << 1) | 1u);
    w_next[node] = w_head[li];
    w_head[li] = node;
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
    if (vals[v] == static_cast<i8>(0)) { vmtf_search = v; }
  }
};

static inline u32 abs_lit32(i32 lit) {
  return static_cast<u32>((lit > 0) ? lit : -lit);
}

static inline u32 lit_watch_idx(i32 lit) {
  return (lit > 0) ? (static_cast<u32>(lit) << 1)
                   : ((static_cast<u32>(-lit) << 1) | 1u);
}

static inline bool is_ascii_ws(u8 c) {
  return c == 32u || (c >= 9u && c <= 13u);
}

static inline u64 pc_put_dec(u8 *dst, u64 cap, u64 pos, u32 val) {
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  u32 div = 1u;
  while (val / 10u >= div) { div = div * 10u; }
  while (div > 0u) {
    u32 d = val / div;
    if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    dst[pos] = static_cast<u8>(48u + d);
    pos = pos + 1ULL; val = val - d * div; div = div / 10u;
  }
  return pos;
}

static inline u32 combined_sort_kind(ProbView const & pv, const u8 *cert_ptr,
                                     u64 sort_x_off, u32 n_sorts_x, u32 sid) {
  if (sid < pv.n_sorts) { return pv.sort_kind(sid); }
  u32 x = sid - pv.n_sorts;
  if (x < n_sorts_x) {
    return read_u32_le(cert_ptr, sort_x_off + static_cast<u64>(x) * 16ULL + 4ULL);
  }
  return 0xFFFFFFFFu;
}

static inline u32 combined_node_op(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_op(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 8ULL) & 0xFFFFu;
}

static inline u32 combined_node_ar(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_ar(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 8ULL) >> 16;
}

static inline u32 combined_node_a0(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_a0(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 0ULL);
}

static inline u32 combined_node_a1(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_a1(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 4ULL);
}

static inline u32 combined_node_sid(ProbView const & pv, const u8 *cert_ptr,
                                    u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_sort(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 12ULL);
}

u64 skip_dimacs_ws(const u8 *buf, u64 pos, u64 end);
bool parse_dimacs_for_lrat(LratCapCtx & g, const u8 *cnf, u64 cnf_len);
optional<u64> peek_dimacs_hdr(const u8 *cnf, u64 cnf_len);
void lrat_backtrack_to(LratCapCtx & g, u32 bt_lvl);
u32 lrat_bcp(LratCapCtx & g);

} // namespace sundance::bv

#endif
"

/-! ## 2. DIMACS Parser & 2WL BCP for `LRAT` Capture (`kissat_lrat_parse`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_parse "
#include \"sundance_kissat_bridge.hpp\"

namespace sundance::bv {

u64 skip_dimacs_ws(const u8 *buf, u64 pos, u64 end) {
  while (pos < end) {
    u8 c = buf[pos];
    if (is_ascii_ws(c)) {
      pos = pos + 1ULL;
    } else if (c == 99u) {
      while (pos < end && buf[pos] != 10u) { pos = pos + 1ULL; }
    } else {
      break;
    }
  }
  return pos;
}

optional<u32> read_dimacs_u32(LratCapCtx & g, const u8 *buf, u64 end) {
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

bool parse_dimacs_for_lrat(LratCapCtx & g, const u8 *cnf, u64 cnf_len) {
  u64 pos = skip_dimacs_ws(cnf, 0ULL, cnf_len);
  if (pos + 6ULL > cnf_len || cnf[pos] != 112u) { return false; }
  pos = pos + 1ULL;
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos + 3ULL > cnf_len || cnf[pos] != 99u || cnf[pos + 1ULL] != 110u ||
      cnf[pos + 2ULL] != 102u) {
    return false;
  }
  pos = pos + 3ULL;
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  g.parse_pos = pos;
  auto mv_opt = read_dimacs_u32(g, cnf, cnf_len);
  if (!mv_opt.has_value()) { return false; }
  g.mv = mv_opt.value_unchecked();
  pos = g.parse_pos;
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  g.parse_pos = pos;
  auto nc_opt = read_dimacs_u32(g, cnf, cnf_len);
  if (!nc_opt.has_value()) { return false; }
  g.nc = nc_opt.value_unchecked();
  pos = g.parse_pos;
  if (g.nc + 2u >= g.max_clauses) { return false; }
  g.pool_len = 0u;
  for (u32 cid = 1u; cid <= g.nc; cid = cid + 1u) {
    u32 start = g.pool_len;
    while (true) {
      pos = skip_dimacs_ws(cnf, pos, cnf_len);
      if (pos >= cnf_len) { return false; }
      bool neg = false;
      if (cnf[pos] == 45u) {
        neg = true;
        pos = pos + 1ULL;
      }
      g.parse_pos = pos;
      auto v_opt = read_dimacs_u32(g, cnf, cnf_len);
      if (!v_opt.has_value()) { return false; }
      u32 v = v_opt.value_unchecked();
      pos = g.parse_pos;
      if (v == 0u) {
        if (neg) { return false; }
        break;
      }
      if (v > g.mv || g.pool_len >= g.pool_cap) { return false; }
      g.lit_pool[g.pool_len] = neg ? -static_cast<i32>(v) : static_cast<i32>(v);
      g.pool_len = g.pool_len + 1u;
    }
    g.cl_off[cid] = start;
    g.cl_len[cid] = g.pool_len - start;
  }
  g.next_cid = g.nc + 1u;
  return true;
}

optional<u64> peek_dimacs_hdr(const u8 *cnf, u64 cnf_len) {
  u64 pos = skip_dimacs_ws(cnf, 0ULL, cnf_len);
  if (pos + 6ULL > cnf_len || cnf[pos] != 112u) { return std::nullopt; }
  pos = pos + 1ULL;
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos + 3ULL > cnf_len || cnf[pos] != 99u || cnf[pos + 1ULL] != 110u ||
      cnf[pos + 2ULL] != 102u) {
    return std::nullopt;
  }
  pos = pos + 3ULL;
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos >= cnf_len || cnf[pos] < 48u || cnf[pos] > 57u) { return std::nullopt; }
  u64 mv = 0ULL;
  while (pos < cnf_len && cnf[pos] >= 48u && cnf[pos] <= 57u) {
    mv = mv * 10ULL + static_cast<u64>(cnf[pos] - 48u);
    if (mv > 1048576ULL) { return std::nullopt; }
    pos = pos + 1ULL;
  }
  while (pos < cnf_len && is_ascii_ws(cnf[pos])) { pos = pos + 1ULL; }
  if (pos >= cnf_len || cnf[pos] < 48u || cnf[pos] > 57u) { return std::nullopt; }
  u64 nc = 0ULL;
  while (pos < cnf_len && cnf[pos] >= 48u && cnf[pos] <= 57u) {
    nc = nc * 10ULL + static_cast<u64>(cnf[pos] - 48u);
    if (nc > 1048576ULL) { return std::nullopt; }
    pos = pos + 1ULL;
  }
  return optional<u64>::some((mv << 32) | nc);
}

void lrat_backtrack_to(LratCapCtx & g, u32 bt_lvl) {
  while (g.trail_len > 0u) {
    i32 top_lit = g.trail[g.trail_len - 1u];
    u32 tv = abs_lit32(top_lit);
    if (g.var_lvl[tv] <= bt_lvl) { break; }
    g.vals[tv] = static_cast<i8>(0);
    g.var_lvl[tv] = 0u;
    g.var_rsn[tv] = 0u;
    if (g.vmtf_search == 0u || g.vmtf_stamp[tv] > g.vmtf_stamp[g.vmtf_search]) {
      g.vmtf_search = tv;
    }
    g.trail_len = g.trail_len - 1u;
  }
  g.qhead = g.trail_len;
  g.dec_lvl = bt_lvl;
}

u32 lrat_bcp(LratCapCtx & g) {
  while (g.qhead < g.trail_len) {
    i32 p = g.trail[g.qhead];
    g.qhead = g.qhead + 1u;
    i32 flit = -p;
    u32 fli = lit_watch_idx(flit);
    u32 node = g.w_head[fli];
    g.w_head[fli] = 0u;
    u32 confl = 0u;
    while (node != 0u) {
      u32 nxt = g.w_next[node];
      if (confl != 0u) {
        g.w_next[node] = g.w_head[fli];
        g.w_head[fli] = node;
        node = nxt;
        continue;
      }
      u32 cid = node >> 1;
      u32 slot = node & 1u;
      u32 off = g.cl_off[cid];
      u32 len = g.cl_len[cid];
      i32 other = g.lit_pool[off + (1u - slot)];
      i8 oval = g.lit_val(other);
      if (oval > static_cast<i8>(0)) {
        g.w_next[node] = g.w_head[fli];
        g.w_head[fli] = node;
        node = nxt;
        continue;
      }
      bool moved = false;
      for (u32 k = 2u; k < len; k = k + 1u) {
        i32 cand = g.lit_pool[off + k];
        if (g.lit_val(cand) >= static_cast<i8>(0)) {
          g.lit_pool[off + slot] = cand;
          g.lit_pool[off + k] = flit;
          g.watch_add(cand, node);
          moved = true;
          break;
        }
      }
      if (!moved) {
        g.w_next[node] = g.w_head[fli];
        g.w_head[fli] = node;
        if (oval < static_cast<i8>(0)) {
          confl = cid;
        } else {
          g.assign_lit(other, g.dec_lvl, cid);
        }
      }
      node = nxt;
    }
    if (confl != 0u) { return confl; }
  }
  return 0u;
}

} // namespace sundance::bv
"

/-! ## 2a. Iterative 1-UIP Binary `LRAT` Prover for DIMACS UNSAT (`kissat_lrat_cap`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_cap "
#include \"sundance_kissat_bridge.hpp\"

namespace sundance::bv {

bool lrat_analyze_and_emit(LratCapCtx & g, u32 confl_cid) {
  g.clear_seen();
  u32 coff = g.cl_off[confl_cid];
  u32 clen = g.cl_len[confl_cid];
  if (g.dec_lvl == 0u) {
    for (u32 k = 0u; k < clen; k = k + 1u) {
      g.mark_seen(abs_lit32(g.lit_pool[coff + k]));
    }
    u32 ti = g.trail_len;
    while (ti > 0u) {
      ti = ti - 1u;
      u32 v = abs_lit32(g.trail[ti]);
      u32 rsn = g.var_rsn[v];
      if (g.seen[v] != 0u && rsn != 0u) {
        u32 roff = g.cl_off[rsn];
        u32 rlen = g.cl_len[rsn];
        for (u32 j = 0u; j < rlen; j = j + 1u) {
          g.mark_seen(abs_lit32(g.lit_pool[roff + j]));
        }
      }
    }
    g.emit_byte(97u); // 'a'
    g.emit_leb128(static_cast<u64>(g.next_cid) << 1);
    g.emit_byte(0u);
    for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
      u32 v = abs_lit32(g.trail[t]);
      if (g.seen[v] != 0u && g.var_rsn[v] != 0u) {
        g.emit_leb128(static_cast<u64>(g.var_rsn[v]) << 1);
      }
    }
    g.emit_leb128(static_cast<u64>(confl_cid) << 1);
    g.emit_byte(0u);
    g.next_cid = g.next_cid + 1u;
    g.clear_seen();
    return g.oom == 0u;
  }
  u32 open_d = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = abs_lit32(g.lit_pool[coff + k]);
    if (g.seen[v] == 0u) {
      g.mark_seen(v);
      g.vmtf_bump(v);
      if (g.var_lvl[v] == g.dec_lvl) { open_d = open_d + 1u; }
    }
  }
  i32 uip_lit = 0;
  u32 ti = g.trail_len;
  while (ti > 0u) {
    ti = ti - 1u;
    i32 tlit = g.trail[ti];
    u32 v = abs_lit32(tlit);
    if (g.seen[v] == 0u || g.var_lvl[v] != g.dec_lvl) { continue; }
    if (open_d <= 1u) {
      uip_lit = tlit;
      break;
    }
    g.res_d[v] = 1u;
    open_d = open_d - 1u;
    u32 rsn = g.var_rsn[v];
    if (rsn != 0u) {
      u32 roff = g.cl_off[rsn];
      u32 rlen = g.cl_len[rsn];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        u32 qv = abs_lit32(g.lit_pool[roff + j]);
        if (g.seen[qv] == 0u) {
          g.mark_seen(qv);
          g.vmtf_bump(qv);
          if (g.var_lvl[qv] == g.dec_lvl) { open_d = open_d + 1u; }
        }
      }
    }
  }
  if (uip_lit == 0) {
    g.clear_seen();
    return false;
  }
  g.learned[0] = -uip_lit;
  g.learned_len = 1u;
  u32 bt_lvl = 0u;
  u32 bt_idx = 1u;
  for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
    i32 tlit = g.trail[t];
    u32 v = abs_lit32(tlit);
    u32 lv = g.var_lvl[v];
    if (g.seen[v] != 0u && lv > 0u && lv < g.dec_lvl) {
      u32 rsn = g.var_rsn[v];
      bool red = false;
      if (rsn != 0u) {
        red = true;
        u32 roff = g.cl_off[rsn];
        u32 rlen = g.cl_len[rsn];
        for (u32 j = 0u; j < rlen; j = j + 1u) {
          u32 qv = abs_lit32(g.lit_pool[roff + j]);
          if (qv != v && g.var_lvl[qv] != 0u && g.seen[qv] == 0u) {
            red = false;
            break;
          }
        }
        if (red) {
          g.res_d[v] = 2u;
          for (u32 j = 0u; j < rlen; j = j + 1u) {
            u32 qv = abs_lit32(g.lit_pool[roff + j]);
            if (g.var_lvl[qv] == 0u) { g.mark_seen(qv); }
          }
        }
      }
      if (!red) {
        u32 idx = g.learned_len;
        g.learned[idx] = -tlit;
        g.learned_len = idx + 1u;
        if (lv > bt_lvl) {
          bt_lvl = lv;
          bt_idx = idx;
        }
      }
    }
  }
  if (g.learned_len >= 2u && bt_idx != 1u) {
    i32 tmp = g.learned[1];
    g.learned[1] = g.learned[bt_idx];
    g.learned[bt_idx] = tmp;
  }
  u32 zt = g.trail_len;
  while (zt > 0u) {
    zt = zt - 1u;
    u32 v = abs_lit32(g.trail[zt]);
    if (g.var_lvl[v] == 0u && g.seen[v] != 0u && g.var_rsn[v] != 0u) {
      u32 roff = g.cl_off[g.var_rsn[v]];
      u32 rlen = g.cl_len[g.var_rsn[v]];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        u32 qv = abs_lit32(g.lit_pool[roff + j]);
        if (g.var_lvl[qv] == 0u) { g.mark_seen(qv); }
      }
    }
  }
  if (g.next_cid >= g.max_clauses ||
      static_cast<u64>(g.pool_len) + static_cast<u64>(g.learned_len) >
          static_cast<u64>(g.pool_cap)) {
    g.clear_seen();
    return false;
  }
  u32 new_cid = g.next_cid;
  g.next_cid = g.next_cid + 1u;
  g.emit_byte(97u); // 'a'
  g.emit_leb128(static_cast<u64>(new_cid) << 1);
  for (u32 j = 0u; j < g.learned_len; j = j + 1u) {
    g.emit_lit_leb(g.learned[j]);
  }
  g.emit_byte(0u);
  for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
    u32 v = abs_lit32(g.trail[t]);
    u32 rsn = g.var_rsn[v];
    if (rsn == 0u) { continue; }
    if ((g.var_lvl[v] == 0u && g.seen[v] != 0u) || g.res_d[v] != 0u) {
      g.emit_leb128(static_cast<u64>(rsn) << 1);
    }
  }
  g.emit_leb128(static_cast<u64>(confl_cid) << 1);
  g.emit_byte(0u);
  if (g.oom != 0u) {
    g.clear_seen();
    return false;
  }
  u32 loff = g.pool_len;
  g.cl_off[new_cid] = loff;
  g.cl_len[new_cid] = g.learned_len;
  for (u32 j = 0u; j < g.learned_len; j = j + 1u) {
    g.lit_pool[loff + j] = g.learned[j];
  }
  g.pool_len = loff + g.learned_len;
  if (g.learned_len >= 2u) {
    g.watch_add(g.lit_pool[loff], new_cid << 1);
    g.watch_add(g.lit_pool[loff + 1u], (new_cid << 1) | 1u);
  }
  lrat_backtrack_to(g, bt_lvl);
  g.assign_lit(-uip_lit, bt_lvl, new_cid);
  g.clear_seen();
  return true;
}

static u32 lrat_luby_u32(u32 i) {
  u32 k = 1u;
  while (k < (1u << 30) && (k << 1) - 1u < i) { k = k << 1; }
  while (i != (k << 1) - 1u) {
    if (i >= k) { i = i - (k - 1u); }
    k = k >> 1;
  }
  return k;
}

static u32 lrat_init_watches(LratCapCtx & g) {
  for (u32 v = 0u; v <= g.mv; v = v + 1u) {
    g.vals[v] = static_cast<i8>(0);
    g.phase[v] = static_cast<i8>(-1);
    g.var_lvl[v] = 0u;
    g.var_rsn[v] = 0u;
    g.seen[v] = 0u;
    g.res_d[v] = 0u;
  }
  g.seen_len = 0u;
  u32 wlim = 2u * g.mv + 2u;
  for (u32 i = 0u; i <= wlim; i = i + 1u) { g.w_head[i] = 0u; }
  g.vmtf_head = g.mv;
  g.vmtf_tail = (g.mv > 0u) ? 1u : 0u;
  g.vmtf_search = g.mv;
  g.cur_stamp = g.mv;
  for (u32 v = 1u; v <= g.mv; v = v + 1u) {
    g.vmtf_prev[v] = (v < g.mv) ? (v + 1u) : 0u;
    g.vmtf_next[v] = (v > 1u) ? (v - 1u) : 0u;
    g.vmtf_stamp[v] = v;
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
      i32 lit = g.lit_pool[off + k];
      u32 v = abs_lit32(lit);
      u8 tag = (lit > 0) ? 1u : 2u;
      if (g.seen[v] == tag) { continue; }
      if (g.seen[v] != 0u) { taut = true; break; }
      g.seen[v] = tag;
      g.lit_pool[off + wlen] = lit;
      wlen = wlen + 1u;
    }
    for (u32 k = 0u; k < wlen; k = k + 1u) {
      g.seen[abs_lit32(g.lit_pool[off + k])] = 0u;
    }
    if (taut) { continue; }
    g.cl_len[cid] = wlen;
    if (wlen == 0u) { return cid; }
    if (wlen == 1u) {
      i32 l0 = g.lit_pool[off];
      i8 lv = g.lit_val(l0);
      if (lv < static_cast<i8>(0)) { return cid; }
      if (lv == static_cast<i8>(0)) { g.assign_lit(l0, 0u, cid); }
    } else {
      g.watch_add(g.lit_pool[off], cid << 1);
      g.watch_add(g.lit_pool[off + 1u], (cid << 1) | 1u);
    }
  }
  return 0u;
}

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap) {
  u64 prf_cap = prf_cap_and_fuel & 0xFFFFFFFFULL;
  u32 max_confls = static_cast<u32>(prf_cap_and_fuel >> 32);
  if (max_confls == 0u) { max_confls = 262144u; }
  auto hdr_opt = peek_dimacs_hdr(cnf_ptr, cnf_len);
  if (!hdr_opt.has_value()) { return 0ULL; }
  u32 hdr_mv = static_cast<u32>(hdr_opt.value_unchecked() >> 32);
  u32 hdr_nc = static_cast<u32>(hdr_opt.value_unchecked() & 0xFFFFFFFFULL);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap < pad + static_cast<u64>(sizeof(LratCapCtx)) + 2048ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  LratCapCtx *g = reinterpret_cast<LratCapCtx *>(wbase);
  u64 off = align8_u64(static_cast<u64>(sizeof(LratCapCtx)));
  u64 v_i8_b  = align8_u64(static_cast<u64>(hdr_mv + 2u));
  u64 v_u32_b = align8_u64(static_cast<u64>(hdr_mv + 2u) * 4ULL);
  u64 w_hd_b  = align8_u64(static_cast<u64>(2u * hdr_mv + 4u) * 4ULL);
  u64 vfixed  = off + 4ULL * v_i8_b + 8ULL * v_u32_b + w_hd_b;
  if (avail <= vfixed + 1024ULL) { return 0ULL; }
  u64 rem = avail - vfixed;
  u64 max_c64 = rem >> 5;
  if (max_c64 > 1048576ULL) { max_c64 = 1048576ULL; }
  if (max_c64 <= static_cast<u64>(hdr_nc) + 16ULL) { max_c64 = rem / 24ULL; }
  if (max_c64 <= static_cast<u64>(hdr_nc) + 3ULL) { return 0ULL; }
  u32 max_c = static_cast<u32>(max_c64);
  u64 c_u32_b = align8_u64(static_cast<u64>(max_c) * 4ULL);
  u64 wn_b    = align8_u64(static_cast<u64>(2u * max_c + 2u) * 4ULL);
  if (rem <= 2ULL * c_u32_b + wn_b + 512ULL) { return 0ULL; }
  g->vals       = reinterpret_cast<i8 *>(wbase + off);  off = off + v_i8_b;
  g->phase      = reinterpret_cast<i8 *>(wbase + off);  off = off + v_i8_b;
  g->seen       = wbase + off;                          off = off + v_i8_b;
  g->res_d      = wbase + off;                          off = off + v_i8_b;
  g->var_lvl    = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->var_rsn    = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->trail      = reinterpret_cast<i32 *>(wbase + off); off = off + v_u32_b;
  g->learned    = reinterpret_cast<i32 *>(wbase + off); off = off + v_u32_b;
  g->vmtf_prev  = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->vmtf_next  = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->vmtf_stamp = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->seen_stk   = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->w_head     = reinterpret_cast<u32 *>(wbase + off); off = off + w_hd_b;
  g->cl_off     = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32_b;
  g->cl_len     = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32_b;
  g->w_next     = reinterpret_cast<u32 *>(wbase + off); off = off + wn_b;
  g->lit_pool   = reinterpret_cast<i32 *>(wbase + off);
  g->pool_cap   = static_cast<u32>((avail - off) >> 2);
  g->max_clauses = max_c;
  g->prf_out = prf_out;
  g->prf_pos = 0ULL;
  g->prf_cap = prf_cap;
  g->oom = 0u;
  if (!parse_dimacs_for_lrat(*g, cnf_ptr, cnf_len) || g->mv != hdr_mv || g->nc != hdr_nc) {
    return 0ULL;
  }
  u32 init_confl = lrat_init_watches(*g);
  if (init_confl != 0u) {
    return lrat_analyze_and_emit(*g, init_confl) ? g->prf_pos : 0ULL;
  }
  u32 confls = 0u;
  u32 luby_idx = 1u;
  u32 next_restart = 64u;
  while (confls < max_confls) {
    u32 confl = lrat_bcp(*g);
    if (confl != 0u) {
      confls = confls + 1u;
      bool was_lvl0 = (g->dec_lvl == 0u);
      if (!lrat_analyze_and_emit(*g, confl)) { return 0ULL; }
      if (was_lvl0) { return g->prf_pos; }
      if (confls >= next_restart) {
        luby_idx = luby_idx + 1u;
        next_restart = confls + 64u * lrat_luby_u32(luby_idx);
        lrat_backtrack_to(*g, 0u);
      }
    } else {
      u32 pick = g->vmtf_search;
      while (pick != 0u && g->vals[pick] != static_cast<i8>(0)) {
        pick = g->vmtf_next[pick];
      }
      g->vmtf_search = pick;
      if (pick == 0u) { return 0ULL; }
      g->dec_lvl = g->dec_lvl + 1u;
      i32 dlit = (g->phase[pick] > static_cast<i8>(0))
                     ? static_cast<i32>(pick) : -static_cast<i32>(pick);
      g->assign_lit(dlit, g->dec_lvl, 0u);
    }
  }
  return 0ULL;
}

u64 capture_binary_lrat(const u8 *cnf_ptr, u64 cnf_len,
                        u8 *prf_out, u64 prf_cap,
                        u8 *work_ptr, u64 work_cap) {
  if (prf_cap > 0xFFFFFFFFULL) { prf_cap = 0xFFFFFFFFULL; }
  return capture_binary_lrat_fueled(cnf_ptr, cnf_len, prf_out, prf_cap, work_ptr, work_cap);
}

} // namespace sundance::bv
"

/-! ## 2b. `QF_BV` vs `QF_BVLIA` Routing Guard & `BVP1(64)` `vmap` Extractor (`kissat_bv_guard`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_bv_guard "
#include \"sundance_kissat_bridge.hpp\"

namespace sundance::bv {

// Classifies reachable PROB DAG for BV routing:
//   0 = reject (non-BV sort, free Int sym/arith QF_BVLIA, UF, DT, Array, Quant)
//   1 = pure QF_BV without Int conversion projections (safe for BvPolyEmit & BvLower)
//   2 = pure QF_BV with closed int2bv/ubv_to_int/sbv_to_int/bvsize projections (BvLower only)
u32 kb_classify_bv_prob(ProbView const & pv, u8 *reach) {
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) { reach[i] = 0u; }
  for (u32 a = 0u; a < pv.n_asserts; a = a + 1u) {
    u32 atid = pv.get_assert(a);
    if (atid >= pv.n_nodes) { return 0u; }
    reach[atid] = 1u;
  }
  u32 idx = pv.n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (reach[idx] == 0u) { continue; }
    u32 op = pv.node_op(idx);
    if (op == NOP_DT_TESTER || op == NOP_FORALL || op == NOP_EXISTS) { return 0u; }
    u32 nc = pv.child_count(idx);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = pv.child_at(idx, k);
      if (ch >= idx) { return 0u; }
      reach[ch] = 1u;
    }
  }
  bool has_int_proj = false;
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    if (reach[i] == 0u) { continue; }
    u32 sk = pv.node_sort_kind(i);
    if (sk != SORT_BOOL && sk != SORT_BV && sk != SORT_INT) { return 0u; }
    u32 op = pv.node_op(i);
    u32 ar = pv.node_ar(i);
    u32 nc = pv.child_count(i);
    if (ar == AR_SYMAPP) { return 0u; }
    if (ar == AR_SYMREF) {
      u32 sym_id = pv.node_a0(i);
      if (sym_id >= pv.n_syms || sk == SORT_INT) { return 0u; }
      u32 ka = read_u32_le(pv.base, pv.sym_off + static_cast<u64>(sym_id) * 16ULL + 4ULL);
      if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u) { return 0u; }
      continue;
    }
    if (op == NOP_STR_LIT || (op >= 0x0080u && op != NOP_PURIFY)) { return 0u; }
    if (op >= 0x0020u && op <= 0x003Eu && !(op >= NOP_INT_LE && op <= NOP_INT_GT)) {
      return 0u;
    }
    if (sk == SORT_INT) {
      if ((op == NOP_INT_POS || op == NOP_INT_NEG) && ar == AR_LITERAL) {
        continue;
      }
      if ((op == NOP_BVSIZE || op == NOP_UBV_TO_INT || op == NOP_SBV_TO_INT) &&
          ar == AR_INLINE1 && pv.node_sort_kind(pv.node_a0(i)) == SORT_BV) {
        has_int_proj = true;
        continue;
      }
      return 0u;
    }
    if (op == NOP_INT_TO_BV) { has_int_proj = true; }
    if (op >= NOP_INT_LE && op <= NOP_INT_GT) { has_int_proj = true; }
    if ((op == NOP_EQ || op == NOP_DISTINCT) && nc >= 2u) {
      u32 csk = pv.node_sort_kind(pv.child_at(i, 0u));
      if (csk == SORT_INT) {
        if (op == NOP_DISTINCT || nc != 2u) { return 0u; }
        has_int_proj = true;
      }
    }
  }
  return has_int_proj ? 2u : 1u;
}

extern \"C\" u64 sundance_bv_can_route_prob(const u8 *prob_ptr, u64 prob_len,
                                            u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap <= pad + pv_sz + 16ULL) { return 0ULL; }
  ProbView *pv = reinterpret_cast<ProbView *>(work_ptr + pad);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  u64 avail = work_cap - pad - pv_sz;
  if (avail < static_cast<u64>(pv->n_nodes) + 1ULL) { return 0ULL; }
  return static_cast<u64>(kb_classify_bv_prob(*pv, work_ptr + pad + pv_sz));
}

// Reconstructs the <=16-entry `vmap` (`[n_vars, vtid_0..vtid_{n_vars-1}]`) matching
// `BvPolyEmit::build_dag_polys` so `sundance_check_bytes` (`sc_check_sub_bvp`) can verify
// `StepOp.subBvp` (0x0085) certificates end-to-end!
u32 kb_extract_bvp64_vmap(ProbView const & pv, u32 width,
                          u8 *scr, u64 scr_cap, u32 *out_vmap17) {
  u64 r_b = align8_u64(static_cast<u64>(pv.n_nodes + 1u));
  u32 stk_cap = pv.n_nodes + pv.n_asserts + 16u;
  u64 s_b = align8_u64(static_cast<u64>(stk_cap) * 4ULL);
  if (scr_cap < r_b + s_b) { return CPC_NONE_ID; }
  u8 *reach = scr;
  u32 *stk = reinterpret_cast<u32 *>(scr + r_b);
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) { reach[i] = 0u; }
  u32 sp = 0u;
  for (u32 a = 0u; a < pv.n_asserts; a = a + 1u) {
    stk[sp] = pv.get_assert(a);
    sp = sp + 1u;
  }
  while (sp > 0u) {
    sp = sp - 1u;
    u32 tid = stk[sp];
    u32 op = pv.node_op(tid);
    u32 nc = pv.child_count(tid);
    if (op == NOP_PURIFY && nc == 1u) {
      stk[sp] = pv.child_at(tid, 0u);
      sp = sp + 1u;
      continue;
    }
    if (op == NOP_AND && nc >= 2u) {
      if (static_cast<u64>(sp) + static_cast<u64>(nc) > static_cast<u64>(stk_cap)) {
        return CPC_NONE_ID;
      }
      for (u32 k = 0u; k < nc; k = k + 1u) {
        stk[sp] = pv.child_at(tid, k);
        sp = sp + 1u;
      }
      continue;
    }
    u32 lhs = CPC_NONE_ID;
    u32 rhs = CPC_NONE_ID;
    if ((op == NOP_EQ || op == NOP_DISTINCT) && nc == 2u) {
      lhs = pv.child_at(tid, 0u);
      rhs = pv.child_at(tid, 1u);
    } else if (op == NOP_NOT && nc == 1u) {
      u32 in0 = pv.child_at(tid, 0u);
      if (pv.node_op(in0) == NOP_EQ && pv.child_count(in0) == 2u) {
        lhs = pv.child_at(in0, 0u);
        rhs = pv.child_at(in0, 1u);
      }
    }
    if (lhs != CPC_NONE_ID && pv.node_sort_kind(lhs) == SORT_BV &&
        pv.node_sort_kind(rhs) == SORT_BV && pv.node_bv_width(lhs) == width &&
        pv.node_bv_width(rhs) == width) {
      reach[lhs] = 1u;
      reach[rhs] = 1u;
    }
  }
  u32 idx = pv.n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (reach[idx] == 0u) { continue; }
    if (pv.node_sort_kind(idx) != SORT_BV || pv.node_bv_width(idx) != width) { continue; }
    u32 op = pv.node_op(idx);
    u32 nc = pv.child_count(idx);
    if (op == NOP_PURIFY || op == NOP_BVNEG || op == NOP_BVADD ||
        op == NOP_BVSUB || op == NOP_BVMUL || op == NOP_BVSHL) {
      for (u32 k = 0u; k < nc; k = k + 1u) { reach[pv.child_at(idx, k)] = 1u; }
    }
  }
  u32 n_vars = 0u;
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    if (reach[i] == 0u) { continue; }
    if (pv.node_sort_kind(i) != SORT_BV || pv.node_bv_width(i) != width) { continue; }
    u32 op = pv.node_op(i);
    u32 ar = pv.node_ar(i);
    u32 nc = pv.child_count(i);
    bool cbv = true;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ck = pv.child_at(i, k);
      if (pv.node_sort_kind(ck) != SORT_BV || pv.node_bv_width(ck) != width) {
        cbv = false;
        break;
      }
    }
    bool handled = false;
    if (op == NOP_BV_LIT && ar == AR_LITERAL) { handled = true; }
    else if ((op == NOP_PURIFY || op == NOP_BVNEG) && nc == 1u && cbv) { handled = true; }
    else if ((op == NOP_BVADD || op == NOP_BVMUL) && nc >= 2u && cbv) { handled = true; }
    else if (op == NOP_BVSUB && nc == 2u && cbv) { handled = true; }
    else if (op == NOP_BVSHL && nc == 2u && cbv) {
      u32 rhs = pv.child_at(i, 1u);
      if (pv.node_op(rhs) == NOP_BV_LIT && pv.node_ar(rhs) == AR_LITERAL) { handled = true; }
    }
    if (!handled) {
      if (n_vars >= 16u) { return CPC_NONE_ID; }
      out_vmap17[1u + n_vars] = i;
      n_vars = n_vars + 1u;
    }
  }
  out_vmap17[0u] = n_vars;
  return n_vars;
}

} // namespace sundance::bv
"

/-! ## 3b. Propositional `Tseitin + Kissat + LRAT -> subLrat` Closure (`kissat_prop_close`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_prop_close "
#include \"sundance_kissat_bridge.hpp\"

namespace sundance::bv {

u32 pc_add_node(PropCloseWs & ws, u32 a0, u32 a1, u32 op, u32 ar, u32 sid) {
  if (ws.oom != 0u || ws.n_nodes >= ws.cap_nodes) { ws.oom = 1u; return 0u; }
  u32 op_ar = (op & 0xFFFFu) | (ar << 16);
  if (ar != AR_POOLED && ar != AR_SYMAPP) {
    u32 lo = (op == NOP_BOOL_FALSE || ws.n_nodes <= 64u) ? 0u : (ws.n_nodes - 64u);
    for (u32 i = lo; i < ws.n_nodes; i = i + 1u) {
      if (ws.nodes[i].op_ar == op_ar && ws.nodes[i].sort_id == sid &&
          ws.nodes[i].a0 == a0 && ws.nodes[i].a1 == a1) { return i; }
    }
  }
  u32 id = ws.n_nodes;
  ws.nodes[id].a0 = a0; ws.nodes[id].a1 = a1;
  ws.nodes[id].op_ar = op_ar; ws.nodes[id].sort_id = sid;
  ws.n_nodes = id + 1u;
  return id;
}

static inline u32 pc_mk_or3_pooled(PropCloseWs & ws, u32 x, u32 y, u32 z) {
  if (ws.oom != 0u || ws.n_pool + 3u > ws.cap_pool) { ws.oom = 1u; return 0u; }
  u32 po = ws.n_pool;
  ws.pool[po] = x; ws.pool[po + 1u] = y; ws.pool[po + 2u] = z;
  ws.n_pool = po + 3u;
  return pc_add_node(ws, po, 3u, NOP_OR, AR_POOLED, ws.bool_sid);
}

void pc_emit_step(PropCloseWs & ws, u32 opc, u32 concl, const u32 *args, u32 na) {
  u32 np = (ws.cur_step_dep != CPC_NONE_ID) ? 1u : 0u;
  if (ws.oom != 0u || ws.n_steps >= ws.cap_steps ||
      ws.n_step_words + 4u + np + na > ws.cap_step_words) {
    ws.oom = 1u; return;
  }
  u32 p = ws.n_step_words;
  ws.step_words[p] = opc & 0xFFFFu; ws.step_words[p + 1u] = concl;
  ws.step_words[p + 2u] = np;       ws.step_words[p + 3u] = na;
  if (np == 1u) { ws.step_words[p + 4u] = ws.cur_step_dep; }
  for (u32 i = 0u; i < na; i = i + 1u) { ws.step_words[p + 4u + np + i] = args[i]; }
  u32 sid = ws.n_steps;
  ws.step_off[sid] = p;
  ws.step_off[sid + 1u] = p + 4u + np + na;
  ws.step_dep[sid] = ws.cur_step_dep;
  ws.cur_step_dep = CPC_NONE_ID;
  ws.cur_cl_step = sid;
  ws.n_step_words = p + 4u + np + na;
  ws.n_steps = sid + 1u;
}

void pc_add_clause(PropCloseWs & ws, const i32 *lits, u32 nl) {
  if (ws.oom != 0u || ws.n_clauses >= ws.cap_clauses || ws.n_cl_lits + nl > ws.cap_cl_lits) {
    ws.oom = 1u; return;
  }
  u32 off = ws.n_cl_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { ws.cl_lits[off + i] = lits[i]; }
  ws.n_cl_lits = off + nl;
  ws.cl_off[ws.n_clauses] = off; ws.cl_len[ws.n_clauses] = nl;
  ws.cl_step[ws.n_clauses] = ws.cur_cl_step;
  ws.n_clauses = ws.n_clauses + 1u;
}

static inline void pc_add_cl2(PropCloseWs & ws, i32 a, i32 b) {
  ws.tmp_cl[0] = a; ws.tmp_cl[1] = b; pc_add_clause(ws, ws.tmp_cl, 2u);
}

static inline void pc_add_cl3(PropCloseWs & ws, i32 a, i32 b, i32 c) {
  ws.tmp_cl[0] = a; ws.tmp_cl[1] = b; ws.tmp_cl[2] = c; pc_add_clause(ws, ws.tmp_cl, 3u);
}

static inline u32 pc_alloc_var(PropCloseWs & ws, u32 tid) {
  if (ws.oom != 0u || tid >= ws.cap_tid_map || ws.n_vars + 1u >= ws.cap_vars) {
    ws.oom = 1u; return 0u;
  }
  if (ws.tid_to_var[tid] != 0u) { return ws.tid_to_var[tid]; }
  u32 v = ws.n_vars + 1u;
  ws.n_vars = v; ws.lit_map_tid[v] = tid; ws.tid_to_var[tid] = v;
  return v;
}

// 6-clause CNF_IMP_* double-negation equivalence gadget (`v_nt <-> -v_t`).
void pc_ensure_not_alias(PropCloseWs & ws, u32 t, u32 nt, u32 nnt) {
  if (ws.oom != 0u || nt >= ws.cap_tid_map) { ws.oom = 1u; return; }
  if (ws.tid_to_var[nt] != 0u) { return; }
  ws.n_alias_added = ws.n_alias_added + 1u;
  i32 vt = static_cast<i32>(pc_alloc_var(ws, t));
  i32 vnt = static_cast<i32>(pc_alloc_var(ws, nt));
  u32 f1 = pc_add_node(ws, t, t, NOP_IMPLIES, AR_INLINE2, ws.bool_sid);
  u32 nf1 = pc_add_node(ws, f1, 0u, NOP_NOT, AR_INLINE1, ws.bool_sid);
  u32 c1 = pc_add_node(ws, f1, t, NOP_OR, AR_INLINE2, ws.bool_sid);
  u32 c2 = pc_add_node(ws, f1, nt, NOP_OR, AR_INLINE2, ws.bool_sid);
  u32 c3 = pc_mk_or3_pooled(ws, nf1, nt, t);
  i32 vf1 = static_cast<i32>(pc_alloc_var(ws, f1));
  u32 f2 = pc_add_node(ws, nt, nt, NOP_IMPLIES, AR_INLINE2, ws.bool_sid);
  u32 nf2 = pc_add_node(ws, f2, 0u, NOP_NOT, AR_INLINE1, ws.bool_sid);
  u32 c4 = pc_add_node(ws, f2, nt, NOP_OR, AR_INLINE2, ws.bool_sid);
  u32 c5 = pc_add_node(ws, f2, nnt, NOP_OR, AR_INLINE2, ws.bool_sid);
  u32 c6 = pc_mk_or3_pooled(ws, nf2, nnt, nt);
  i32 vf2 = static_cast<i32>(pc_alloc_var(ws, f2));
  if (ws.oom != 0u) { return; }
  ws.tmp_args[0] = f1;
  pc_emit_step(ws, STEP_OP_CNF_IMP_NEG1, c1, ws.tmp_args, 1u); pc_add_cl2(ws, vf1, vt);
  pc_emit_step(ws, STEP_OP_CNF_IMP_NEG2, c2, ws.tmp_args, 1u); pc_add_cl2(ws, vf1, -vt);
  pc_emit_step(ws, STEP_OP_CNF_IMP_POS,  c3, ws.tmp_args, 1u); pc_add_cl3(ws, -vf1, vnt, vt);
  ws.tmp_args[0] = f2;
  pc_emit_step(ws, STEP_OP_CNF_IMP_NEG1, c4, ws.tmp_args, 1u); pc_add_cl2(ws, vf2, vnt);
  pc_emit_step(ws, STEP_OP_CNF_IMP_NEG2, c5, ws.tmp_args, 1u); pc_add_cl2(ws, vf2, -vnt);
  pc_emit_step(ws, STEP_OP_CNF_IMP_POS,  c6, ws.tmp_args, 1u); pc_add_cl3(ws, -vf2, -vnt, -vt);
}

i32 pc_term_to_lit(PropCloseWs & ws, u32 tid) {
  if (ws.oom != 0u || tid >= ws.n_nodes) { ws.oom = 1u; return 0; }
  if (tid < ws.cap_tid_map && ws.tid_to_var[tid] != 0u) {
    return static_cast<i32>(ws.tid_to_var[tid]);
  }
  u32 op = ws.nodes[tid].op_ar & 0xFFFFu;
  u32 ar = ws.nodes[tid].op_ar >> 16;
  if (op == NOP_NOT && ar == AR_INLINE1) {
    u32 inner = ws.nodes[tid].a0;
    if (inner < ws.cap_tid_map && ws.tid_to_var[inner] != 0u) {
      return -static_cast<i32>(ws.tid_to_var[inner]);
    }
    if ((ws.nodes[inner].op_ar & 0xFFFFu) == NOP_NOT &&
        (ws.nodes[inner].op_ar >> 16) == AR_INLINE1) {
      pc_ensure_not_alias(ws, ws.nodes[inner].a0, inner, tid);
      return (ws.oom != 0u) ? 0 : -static_cast<i32>(ws.tid_to_var[inner]);
    }
    return -static_cast<i32>(pc_alloc_var(ws, inner));
  }
  return static_cast<i32>(pc_alloc_var(ws, tid));
}

u64 pc_write_dimacs(PropCloseWs const & ws, u8 *dst, u64 cap) {
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = pc_put_dec(dst, cap, 6ULL, ws.n_vars);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = pc_put_dec(dst, cap, pos + 1ULL, ws.n_clauses);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < ws.n_clauses; ci = ci + 1u) {
    u32 off = ws.cl_off[ci]; u32 len = ws.cl_len[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      i32 l = ws.cl_lits[off + j];
      if (l < 0) { if (pos >= cap) { return 0ULL; } dst[pos] = 45u; pos = pos + 1ULL; l = -l; }
      pos = pc_put_dec(dst, cap, pos, static_cast<u32>(l));
      if (pos + 1ULL >= cap) { return 0ULL; }
      dst[pos] = 32u; pos = pos + 1ULL;
    }
    if (pos + 2ULL > cap) { return 0ULL; }
    dst[pos] = 48u; dst[pos + 1ULL] = 10u; pos = pos + 2ULL;
  }
  return pos;
}

u64 pc_serialize_merged_prob(ProbView const & pv, PropCloseWs const & ws, u8 *dst, u64 cap) {
  u64 sym_off    = align8_u64(64ULL + static_cast<u64>(pv.n_sorts) * 16ULL);
  u64 node_off   = align8_u64(sym_off + static_cast<u64>(pv.n_syms) * 16ULL);
  u64 pool_off   = align8_u64(node_off + static_cast<u64>(ws.n_nodes) * 16ULL);
  u64 lit_off    = align8_u64(pool_off + static_cast<u64>(ws.n_pool) * 4ULL);
  u64 assert_off = align8_u64(lit_off + static_cast<u64>(pv.n_lit) * 8ULL);
  u64 lemma_off  = align8_u64(assert_off + static_cast<u64>(pv.n_asserts) * 4ULL);
  u64 dt_off     = align8_u64(lemma_off + static_cast<u64>(pv.n_lemmas) * 4ULL);
  u64 total      = align8_u64(dt_off + static_cast<u64>(pv.n_dt) * 4ULL);
  if (total > cap || total > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < total; z = z + 1ULL) { dst[z] = 0u; }
  write_u32_le(dst, 0ULL, CPC_PROB_MAGIC);  write_u32_le(dst, 4ULL, CPC_WIRE_VERSION);
  write_u32_le(dst, 8ULL, pv.n_sorts);      write_u32_le(dst, 12ULL, pv.n_syms);
  write_u32_le(dst, 16ULL, ws.n_nodes);     write_u32_le(dst, 20ULL, ws.n_pool);
  write_u32_le(dst, 24ULL, pv.n_lit);       write_u32_le(dst, 28ULL, pv.n_asserts);
  write_u32_le(dst, 32ULL, pv.n_lemmas);    write_u32_le(dst, 36ULL, pv.n_dt);
  write_u32_le(dst, 40ULL, static_cast<u32>(total));
  u64 pre_nodes = static_cast<u64>(pv.n_sorts + pv.n_syms) * 16ULL;
  for (u64 b = 0ULL; b < pre_nodes; b = b + 1ULL) { dst[64ULL + b] = pv.base[64ULL + b]; }
  for (u32 i = 0u; i < ws.n_nodes; i = i + 1u) {
    u64 no = node_off + static_cast<u64>(i) * 16ULL;
    write_u32_le(dst, no + 0ULL, ws.nodes[i].a0);
    write_u32_le(dst, no + 4ULL, ws.nodes[i].a1);
    write_u32_le(dst, no + 8ULL, ws.nodes[i].op_ar);
    write_u32_le(dst, no + 12ULL, ws.nodes[i].sort_id);
  }
  for (u32 i = 0u; i < ws.n_pool; i = i + 1u) {
    write_u32_le(dst, pool_off + static_cast<u64>(i) * 4ULL, ws.pool[i]);
  }
  for (u32 i = 0u; i < pv.n_lit; i = i + 1u) {
    write_u64_le(dst, lit_off + static_cast<u64>(i) * 8ULL, pv.get_lit(i));
  }
  u64 old_lem = align8_u64(pv.assert_off + static_cast<u64>(pv.n_asserts) * 4ULL);
  u64 old_dt  = align8_u64(old_lem + static_cast<u64>(pv.n_lemmas) * 4ULL);
  for (u32 i = 0u; i < pv.n_asserts; i = i + 1u) {
    write_u32_le(dst, assert_off + static_cast<u64>(i) * 4ULL, pv.get_assert(i));
  }
  for (u32 i = 0u; i < pv.n_lemmas; i = i + 1u) {
    write_u32_le(dst, lemma_off + static_cast<u64>(i) * 4ULL,
                 read_u32_le(pv.base, old_lem + static_cast<u64>(i) * 4ULL));
  }
  for (u32 i = 0u; i < pv.n_dt; i = i + 1u) {
    write_u32_le(dst, dt_off + static_cast<u64>(i) * 4ULL,
                 read_u32_le(pv.base, old_dt + static_cast<u64>(i) * 4ULL));
  }
  return total;
}

} // namespace sundance::bv
"

/-! ## 3b2. Backward `LRAT` UNSAT-Core Trimmer & `subLrat` Emitter (`kissat_prop_trim`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_prop_trim "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
}

namespace sundance::bv {

static inline u64 rd_leb_u32(const u8 *buf, u64 end, u64 pos) {
  u64 acc = 0ULL;
  u32 sh = 0u;
  while (pos < end && sh < 35u) {
    u8 b = buf[pos];
    pos = pos + 1ULL;
    acc = acc | (static_cast<u64>(b & 127u) << sh);
    if ((b & 128u) == 0u) {
      if (acc > 0xFFFFFFFFULL || pos > 0x7FFFFFFFULL) { return 0xFFFFFFFFFFFFFFFFULL; }
      return (pos << 32) | acc;
    }
    sh = sh + 7u;
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

static inline u64 wr_leb_u64(u8 *dst, u64 cap, u64 pos, u64 v) {
  while (v >= 128ULL) {
    if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
    dst[pos] = static_cast<u8>((v & 127ULL) | 128ULL);
    pos = pos + 1ULL;
    v = v >> 7;
  }
  if (pos >= cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  dst[pos] = static_cast<u8>(v);
  return pos + 1ULL;
}

static inline u64 skip_leb_zeros_term(const u8 *buf, u64 end, u64 pos) {
  while (true) {
    u64 r = rd_leb_u32(buf, end, pos);
    if (r == 0xFFFFFFFFFFFFFFFFULL) { return r; }
    pos = r >> 32;
    if ((r & 0xFFFFFFFFULL) == 0ULL) { return pos; }
  }
}

static u64 pc_write_trimmed_dimacs(PropCloseWs const & ws, const u8 *used_c, const u32 *map_v,
                                   u64 nv_and_nc, u8 *dst, u64 cap) {
  u32 core_nv = static_cast<u32>(nv_and_nc >> 32);
  u32 core_nc = static_cast<u32>(nv_and_nc & 0xFFFFFFFFULL);
  if (cap < 16ULL) { return 0ULL; }
  dst[0] = 112u; dst[1] = 32u; dst[2] = 99u; dst[3] = 110u; dst[4] = 102u; dst[5] = 32u;
  u64 pos = pc_put_dec(dst, cap, 6ULL, core_nv);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 32u; pos = pc_put_dec(dst, cap, pos + 1ULL, core_nc);
  if (pos >= cap) { return 0ULL; }
  dst[pos] = 10u; pos = pos + 1ULL;
  for (u32 ci = 0u; ci < ws.n_clauses; ci = ci + 1u) {
    if (used_c[ci + 1u] == 0u) { continue; }
    u32 off = ws.cl_off[ci]; u32 len = ws.cl_len[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      i32 l = ws.cl_lits[off + j];
      if (l < 0) { if (pos >= cap) { return 0ULL; } dst[pos] = 45u; pos = pos + 1ULL; l = -l; }
      u32 nv = map_v[static_cast<u32>(l)];
      pos = pc_put_dec(dst, cap, pos, nv);
      if (pos + 1ULL >= cap) { return 0ULL; }
      dst[pos] = 32u; pos = pos + 1ULL;
    }
    if (pos + 2ULL > cap) { return 0ULL; }
    dst[pos] = 48u; dst[pos + 1ULL] = 10u; pos = pos + 2ULL;
  }
  return pos;
}

u64 pc_trim_emit_sub_lrat(PropCloseWs const & ws, const u8 *lr_buf, u64 lr_len_and_cap,
                          u8 *pay_dst, u8 *k_work, u64 k_wcap) {
  u64 lr_len = lr_len_and_cap & 0xFFFFFFFFULL;
  u64 pay_cap = lr_len_and_cap >> 32;
  if (lr_len > 0x7FFFFFFFULL) { return 0ULL; }
  u64 pos = 0ULL; u32 n_rec = 0u;
  while (pos < lr_len) {
    if (lr_buf[pos] != 97u) { return 0ULL; }
    u64 r0 = rd_leb_u32(lr_buf, lr_len, pos + 1ULL);
    if (r0 == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    u32 tv = static_cast<u32>(r0 & 0xFFFFFFFFULL);
    if ((tv & 1u) != 0u || (tv >> 1) != ws.n_clauses + 1u + n_rec) { return 0ULL; }
    pos = skip_leb_zeros_term(lr_buf, lr_len, r0 >> 32);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    pos = skip_leb_zeros_term(lr_buf, lr_len, pos);
    if (pos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    n_rec = n_rec + 1u;
  }
  if (n_rec == 0u || pos != lr_len) { return 0ULL; }

  u32 tot_cid = ws.n_clauses + n_rec;
  u64 b_ro = align8_u64(static_cast<u64>(n_rec + 1u) * 8ULL);
  u64 b_uc = align8_u64(static_cast<u64>(tot_cid + 2u));
  u64 b_mc = align8_u64(static_cast<u64>(tot_cid + 2u) * 4ULL);
  u64 b_mv = align8_u64(static_cast<u64>(ws.n_vars + 2u) * 4ULL);
  u64 b_us = align8_u64(static_cast<u64>(ws.n_steps + 2u));
  u64 b_ms = align8_u64(static_cast<u64>(ws.n_steps + 2u) * 4ULL);
  u64 ko = 0ULL;
  if (k_wcap <= b_ro + b_uc + b_mc + b_mv + b_us + b_ms + 8192ULL) { return 0ULL; }
  u64 *rec_off = reinterpret_cast<u64 *>(k_work + ko); ko = ko + b_ro;
  u8  *used_c  = k_work + ko;                          ko = ko + b_uc;
  u32 *map_c   = reinterpret_cast<u32 *>(k_work + ko); ko = ko + b_mc;
  u32 *map_v   = reinterpret_cast<u32 *>(k_work + ko); ko = ko + b_mv;
  u8  *used_s  = k_work + ko;                          ko = ko + b_us;
  u32 *map_s   = reinterpret_cast<u32 *>(k_work + ko); ko = ko + b_ms;
  u64 rem = k_wcap - ko;
  u64 tdm_cap = align8_u64(rem >> 2); u64 tlr_cap = align8_u64(rem >> 2);
  if (tdm_cap < 256ULL || rem <= tdm_cap + tlr_cap + 4096ULL) { return 0ULL; }
  u8 *tdm = k_work + ko; u8 *tlr = tdm + tdm_cap;
  u8 *tchk = tlr + tlr_cap; u64 tchk_cap = rem - tdm_cap - tlr_cap;

  for (u32 i = 0u; i <= tot_cid + 1u; i = i + 1u) { used_c[i] = 0u; map_c[i] = 0u; }
  for (u32 i = 0u; i <= ws.n_vars + 1u; i = i + 1u) { map_v[i] = 0u; }
  for (u32 i = 0u; i <= ws.n_steps + 1u; i = i + 1u) { used_s[i] = 0u; map_s[i] = 0u; }
  pos = 0ULL;
  for (u32 r = 0u; r < n_rec; r = r + 1u) {
    rec_off[r] = pos;
    u64 r0 = rd_leb_u32(lr_buf, lr_len, pos + 1ULL);
    pos = skip_leb_zeros_term(lr_buf, lr_len, r0 >> 32);
    pos = skip_leb_zeros_term(lr_buf, lr_len, pos);
  }
  rec_off[n_rec] = lr_len;
  used_c[tot_cid] = 1u;
  u32 ri = n_rec;
  while (ri > 0u) {
    ri = ri - 1u;
    u32 rcid = ws.n_clauses + 1u + ri;
    if (used_c[rcid] == 0u) { continue; }
    u64 r0 = rd_leb_u32(lr_buf, lr_len, rec_off[ri] + 1ULL);
    u64 p = skip_leb_zeros_term(lr_buf, lr_len, r0 >> 32);
    while (true) {
      u64 rh = rd_leb_u32(lr_buf, lr_len, p);
      if (rh == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
      p = rh >> 32;
      u32 hv = static_cast<u32>(rh & 0xFFFFFFFFULL);
      if (hv == 0u) { break; }
      if ((hv & 1u) != 0u) { return 0ULL; }
      u32 h = hv >> 1;
      if (h == 0u || h >= rcid) { return 0ULL; }
      used_c[h] = 1u;
    }
  }

  u32 core_nc = 0u; u32 core_nv = 0u;
  for (u32 ci = 0u; ci < ws.n_clauses; ci = ci + 1u) {
    if (used_c[ci + 1u] == 0u) { continue; }
    core_nc = core_nc + 1u; map_c[ci + 1u] = core_nc;
    u32 st = ws.cl_step[ci];
    if (st >= ws.n_steps) { return 0ULL; }
    used_s[st] = 1u;
    u32 dep = ws.step_dep[st];
    while (dep != CPC_NONE_ID && dep < ws.n_steps && used_s[dep] == 0u) {
      used_s[dep] = 1u; dep = ws.step_dep[dep];
    }
    u32 off = ws.cl_off[ci]; u32 len = ws.cl_len[ci];
    for (u32 j = 0u; j < len; j = j + 1u) {
      u32 ov = abs_lit32(ws.cl_lits[off + j]);
      if (ov == 0u || ov > ws.n_vars) { return 0ULL; }
      if (map_v[ov] == 0u) { core_nv = core_nv + 1u; map_v[ov] = core_nv; }
    }
  }
  if (core_nc == 0u || core_nv == 0u) { return 0ULL; }
  u32 next_lcid = core_nc;
  for (u32 r = 0u; r < n_rec; r = r + 1u) {
    u32 rcid = ws.n_clauses + 1u + r;
    if (used_c[rcid] == 0u) { continue; }
    next_lcid = next_lcid + 1u; map_c[rcid] = next_lcid;
    u64 r0 = rd_leb_u32(lr_buf, lr_len, rec_off[r] + 1ULL);
    u64 p = r0 >> 32;
    while (true) {
      u64 rl = rd_leb_u32(lr_buf, lr_len, p);
      if (rl == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
      p = rl >> 32;
      u32 lv = static_cast<u32>(rl & 0xFFFFFFFFULL);
      if (lv == 0u) { break; }
      u32 ov = lv >> 1;
      if (ov == 0u || ov > ws.n_vars) { return 0ULL; }
      if (map_v[ov] == 0u) { core_nv = core_nv + 1u; map_v[ov] = core_nv; }
    }
  }

  u64 tdm_len = pc_write_trimmed_dimacs(
      ws, used_c, map_v, (static_cast<u64>(core_nv) << 32) | static_cast<u64>(core_nc),
      tdm, tdm_cap);
  if (tdm_len == 0ULL) { return 0ULL; }
  u64 tlr_len = 0ULL;
  for (u32 r = 0u; r < n_rec; r = r + 1u) {
    u32 rcid = ws.n_clauses + 1u + r;
    if (used_c[rcid] == 0u) { continue; }
    if (tlr_len >= tlr_cap) { return 0ULL; }
    tlr[tlr_len] = 97u;
    tlr_len = wr_leb_u64(tlr, tlr_cap, tlr_len + 1ULL, static_cast<u64>(map_c[rcid]) << 1);
    if (tlr_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    u64 r0 = rd_leb_u32(lr_buf, lr_len, rec_off[r] + 1ULL);
    u64 p = r0 >> 32;
    while (true) {
      u64 rl = rd_leb_u32(lr_buf, lr_len, p);
      p = rl >> 32;
      u32 lv = static_cast<u32>(rl & 0xFFFFFFFFULL);
      if (lv == 0u) { break; }
      u64 nv = static_cast<u64>(map_v[lv >> 1]);
      tlr_len = wr_leb_u64(tlr, tlr_cap, tlr_len, (nv << 1) | static_cast<u64>(lv & 1u));
      if (tlr_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    }
    if (tlr_len >= tlr_cap) { return 0ULL; }
    tlr[tlr_len] = 0u; tlr_len = tlr_len + 1ULL;
    while (true) {
      u64 rh = rd_leb_u32(lr_buf, lr_len, p);
      p = rh >> 32;
      u32 hv = static_cast<u32>(rh & 0xFFFFFFFFULL);
      if (hv == 0u) { break; }
      u64 nh = static_cast<u64>(map_c[hv >> 1]);
      if (nh == 0ULL) { return 0ULL; }
      tlr_len = wr_leb_u64(tlr, tlr_cap, tlr_len, nh << 1);
      if (tlr_len == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    }
    if (tlr_len >= tlr_cap) { return 0ULL; }
    tlr[tlr_len] = 0u; tlr_len = tlr_len + 1ULL;
  }
  if (tlr_len == 0ULL ||
      lrat_check_bytes(tdm, tdm_len, tlr, tlr_len, tchk, tchk_cap) != 1ULL) {
    return 0ULL;
  }

  u32 core_steps = 0u; u32 core_sw = 0u;
  for (u32 s = 0u; s < ws.n_steps; s = s + 1u) {
    if (used_s[s] != 0u) {
      map_s[s] = core_steps; core_steps = core_steps + 1u;
      core_sw = core_sw + (ws.step_off[s + 1u] - ws.step_off[s]);
    }
  }
  u32 final_sw = core_sw + 4u + core_nc + 6u;
  u64 lm_len = static_cast<u64>(core_nv) * 8ULL;
  u64 dm_off = align8_u64(lm_len);
  u64 lr_off = align8_u64(dm_off + tdm_len);
  u64 aux_tot = align8_u64(lr_off + tlr_len);
  u64 c_aux_off = align8_u64(64ULL + static_cast<u64>(final_sw) * 4ULL);
  u64 c_tot = align8_u64(c_aux_off + aux_tot);
  if (c_tot > pay_cap || aux_tot > 0x20000000ULL) { return 0ULL; }
  for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { pay_dst[z] = 0u; }
  write_u32_le(pay_dst, 0ULL, CPC_CERT_MAGIC);
  write_u32_le(pay_dst, 4ULL, CPC_WIRE_VERSION);
  write_u32_le(pay_dst, 28ULL, core_steps + 1u);
  write_u32_le(pay_dst, 32ULL, final_sw);
  write_u32_le(pay_dst, 40ULL, 65536u);
  write_u32_le(pay_dst, 44ULL, static_cast<u32>(aux_tot));
  u64 wpos = 64ULL;
  for (u32 s = 0u; s < ws.n_steps; s = s + 1u) {
    if (used_s[s] == 0u) { continue; }
    u32 w0 = ws.step_off[s];
    u32 snp = ws.step_words[w0 + 2u];
    for (u32 w = w0; w < ws.step_off[s + 1u]; w = w + 1u) {
      u32 wv = (w >= w0 + 4u && w < w0 + 4u + snp) ? map_s[ws.step_words[w]] : ws.step_words[w];
      write_u32_le(pay_dst, wpos, wv); wpos = wpos + 4ULL;
    }
  }
  write_u32_le(pay_dst, wpos + 0ULL, STEP_OP_SUB_LRAT);
  write_u32_le(pay_dst, wpos + 4ULL, ws.false_tid);
  write_u32_le(pay_dst, wpos + 8ULL, core_nc);
  write_u32_le(pay_dst, wpos + 12ULL, 6u);
  wpos = wpos + 16ULL;
  for (u32 ci = 0u; ci < ws.n_clauses; ci = ci + 1u) {
    if (used_c[ci + 1u] != 0u) {
      write_u32_le(pay_dst, wpos, map_s[ws.cl_step[ci]]); wpos = wpos + 4ULL;
    }
  }
  write_u32_le(pay_dst, wpos + 0ULL, 0u);
  write_u32_le(pay_dst, wpos + 4ULL, core_nv);
  write_u32_le(pay_dst, wpos + 8ULL, static_cast<u32>(dm_off));
  write_u32_le(pay_dst, wpos + 12ULL, static_cast<u32>(tdm_len));
  write_u32_le(pay_dst, wpos + 16ULL, static_cast<u32>(lr_off));
  write_u32_le(pay_dst, wpos + 20ULL, static_cast<u32>(tlr_len));
  for (u32 ov = 1u; ov <= ws.n_vars; ov = ov + 1u) {
    u32 nv = map_v[ov];
    if (nv != 0u) {
      u64 lo = c_aux_off + static_cast<u64>(nv - 1u) * 8ULL;
      write_u32_le(pay_dst, lo, nv); write_u32_le(pay_dst, lo + 4ULL, ws.lit_map_tid[ov]);
    }
  }
  for (u64 b = 0ULL; b < tdm_len; b = b + 1ULL) { pay_dst[c_aux_off + dm_off + b] = tdm[b]; }
  for (u64 b = 0ULL; b < tlr_len; b = b + 1ULL) { pay_dst[c_aux_off + lr_off + b] = tlr[b]; }
  return c_tot;
}

void pc_write_scpr_hdr(u8 *out_ptr, u32 verdict_flags, u32 plen,
                       u32 pay_off, u32 pay_len, u32 n_steps) {
  write_u32_le(out_ptr, 0ULL, SCPR_RES_MAGIC);
  write_u32_le(out_ptr, 4ULL, verdict_flags & 0xFFFFu);
  write_u32_le(out_ptr, 8ULL, 32u);            write_u32_le(out_ptr, 12ULL, plen);
  write_u32_le(out_ptr, 16ULL, pay_off);       write_u32_le(out_ptr, 20ULL, pay_len);
  write_u32_le(out_ptr, 24ULL, n_steps);       write_u32_le(out_ptr, 28ULL, verdict_flags >> 16);
}

u64 pc_write_sym_satm(ProbView const & pv, PropCloseWs const & ws,
                      const i8 *vals, u64 kissat_mv, u8 *dst, u64 cap) {
  u32 mv = pv.n_syms + 1u;
  if (8ULL + static_cast<u64>(mv) > cap) { return 0ULL; }
  write_u32_le(dst, 0ULL, SATM_MODEL_MAGIC);
  write_u32_le(dst, 4ULL, mv);
  for (u32 i = 0u; i < mv; i = i + 1u) { dst[8ULL + static_cast<u64>(i)] = 0u; }
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    if (pv.node_op(i) == NOP_SYM_REF && pv.node_ar(i) == AR_SYMREF) {
      u32 sy = pv.node_a0(i);
      u32 v = (i < ws.cap_tid_map) ? ws.tid_to_var[i] : 0u;
      if (sy < pv.n_syms && v != 0u && vals != nullptr &&
          static_cast<u64>(v - 1u) < kissat_mv &&
          vals[static_cast<u64>(v - 1u) << 1] > static_cast<i8>(0)) {
        dst[8ULL + static_cast<u64>(sy + 1u)] = 1u;
      }
    }
  }
  return 8ULL + static_cast<u64>(mv);
}

u64 pc_emit_sub_lrat_cert(PropCloseWs const & ws, const u8 *dm_buf, u64 dm_len,
                          const u8 *lr_buf, u64 lr_len_and_cap, u8 *pay_dst) {
  u64 lr_len = lr_len_and_cap & 0xFFFFFFFFULL;
  u64 pay_cap = lr_len_and_cap >> 32;
  u32 n_prior = ws.n_steps;
  u32 final_sw = ws.n_step_words + 4u + n_prior + 6u;
  u64 lm_len = static_cast<u64>(ws.n_vars) * 8ULL;
  u64 dm_off = align8_u64(lm_len);
  u64 lr_off = align8_u64(dm_off + dm_len);
  u64 aux_tot = align8_u64(lr_off + lr_len);
  u64 c_aux_off = align8_u64(64ULL + static_cast<u64>(final_sw) * 4ULL);
  u64 c_tot = align8_u64(c_aux_off + aux_tot);
  if (c_tot > pay_cap || aux_tot > 0x20000000ULL) { return 0ULL; }
  for (u64 z = 0ULL; z < c_tot; z = z + 1ULL) { pay_dst[z] = 0u; }
  write_u32_le(pay_dst, 0ULL, CPC_CERT_MAGIC); write_u32_le(pay_dst, 4ULL, CPC_WIRE_VERSION);
  write_u32_le(pay_dst, 28ULL, n_prior + 1u);  write_u32_le(pay_dst, 32ULL, final_sw);
  write_u32_le(pay_dst, 40ULL, 65536u);
  write_u32_le(pay_dst, 44ULL, static_cast<u32>(aux_tot));
  for (u32 i = 0u; i < ws.n_step_words; i = i + 1u) {
    write_u32_le(pay_dst, 64ULL + static_cast<u64>(i) * 4ULL, ws.step_words[i]);
  }
  u64 ls_off = 64ULL + static_cast<u64>(ws.n_step_words) * 4ULL;
  write_u32_le(pay_dst, ls_off + 0ULL, STEP_OP_SUB_LRAT);
  write_u32_le(pay_dst, ls_off + 4ULL, ws.false_tid);
  write_u32_le(pay_dst, ls_off + 8ULL, n_prior);
  write_u32_le(pay_dst, ls_off + 12ULL, 6u);
  for (u32 p = 0u; p < n_prior; p = p + 1u) {
    write_u32_le(pay_dst, ls_off + 16ULL + static_cast<u64>(p) * 4ULL, p);
  }
  u64 la_off = ls_off + 16ULL + static_cast<u64>(n_prior) * 4ULL;
  write_u32_le(pay_dst, la_off + 0ULL, 0u);
  write_u32_le(pay_dst, la_off + 4ULL, ws.n_vars);
  write_u32_le(pay_dst, la_off + 8ULL, static_cast<u32>(dm_off));
  write_u32_le(pay_dst, la_off + 12ULL, static_cast<u32>(dm_len));
  write_u32_le(pay_dst, la_off + 16ULL, static_cast<u32>(lr_off));
  write_u32_le(pay_dst, la_off + 20ULL, static_cast<u32>(lr_len));
  for (u32 v = 1u; v <= ws.n_vars; v = v + 1u) {
    u64 lo = c_aux_off + static_cast<u64>(v - 1u) * 8ULL;
    write_u32_le(pay_dst, lo, v); write_u32_le(pay_dst, lo + 4ULL, ws.lit_map_tid[v]);
  }
  for (u64 b = 0ULL; b < dm_len; b = b + 1ULL) { pay_dst[c_aux_off + dm_off + b] = dm_buf[b]; }
  for (u64 b = 0ULL; b < lr_len; b = b + 1ULL) { pay_dst[c_aux_off + lr_off + b] = lr_buf[b]; }
  return c_tot;
}

} // namespace sundance::bv
"

/-! ## 3c. Propositional `FrontendSummary` Bundler & SMT-LIB2 Entrypoints (`kissat_prop_entry`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_prop_entry "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 kissat_solve_bytes(const u8 *cnf_ptr, u64 cnf_len, u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
}

namespace sundance::bv {

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel, u8 *work_ptr, u64 work_cap);
u32 pc_add_node(PropCloseWs & ws, u32 a0, u32 a1, u32 op, u32 ar, u32 sid);
void pc_emit_step(PropCloseWs & ws, u32 opc, u32 concl, const u32 *args, u32 na);
void pc_add_clause(PropCloseWs & ws, const i32 *lits, u32 nl);
i32 pc_term_to_lit(PropCloseWs & ws, u32 tid);
void pc_ensure_not_alias(PropCloseWs & ws, u32 t, u32 nt, u32 nnt);
u64 pc_write_dimacs(PropCloseWs const & ws, u8 *dst, u64 cap);
u64 pc_serialize_merged_prob(ProbView const & pv, PropCloseWs const & ws, u8 *dst, u64 cap);
u64 pc_trim_emit_sub_lrat(PropCloseWs const & ws, const u8 *lr_buf, u64 lr_len_and_cap,
                          u8 *pay_dst, u8 *k_work, u64 k_wcap);
void pc_write_scpr_hdr(u8 *out_ptr, u32 verdict_flags, u32 plen,
                       u32 pay_off, u32 pay_len, u32 n_steps);
u64 pc_write_sym_satm(ProbView const & pv, PropCloseWs const & ws,
                      const i8 *vals, u64 kissat_mv, u8 *dst, u64 cap);
u64 pc_emit_sub_lrat_cert(PropCloseWs const & ws, const u8 *dm_buf, u64 dm_len,
                          const u8 *lr_buf, u64 lr_len_and_cap, u8 *pay_dst);

static inline bool pc_is_tseitin_op(PropCloseWs const & ws, u32 tid) {
  u32 op = ws.nodes[tid].op_ar & 0xFFFFu;
  if (op == NOP_AND || op == NOP_OR || op == NOP_IMPLIES || op == NOP_XOR) { return true; }
  if (op == NOP_EQ) {
    u32 c0 = ((ws.nodes[tid].op_ar >> 16) == AR_POOLED)
               ? ws.pool[ws.nodes[tid].a0] : ws.nodes[tid].a0;
    return c0 < ws.n_nodes && ws.nodes[c0].sort_id == ws.bool_sid;
  }
  if (op == NOP_ITE) {
    return ws.nodes[tid].sort_id == ws.bool_sid;
  }
  return false;
}

static inline bool pc_is_pure_bool_atom(PropCloseWs const & ws, u32 tid) {
  if (tid >= ws.n_nodes) { return false; }
  u32 op = ws.nodes[tid].op_ar & 0xFFFFu;
  if (op == NOP_BOOL_TRUE || op == NOP_BOOL_FALSE || op == NOP_NOT) { return false; }
  return !pc_is_tseitin_op(ws, tid);
}

static bool pc_is_pure_clause_or(PropCloseWs const & ws, u32 tid) {
  if (tid >= ws.n_nodes) { return false; }
  u32 op = ws.nodes[tid].op_ar & 0xFFFFu;
  u32 ar = ws.nodes[tid].op_ar >> 16;
  if (op != NOP_OR || (ar != AR_INLINE2 && ar != AR_POOLED)) { return false; }
  u32 nc = (ar == AR_INLINE2) ? 2u : ws.nodes[tid].a1;
  if (nc < 2u) { return false; }
  for (u32 i = 0u; i < nc; i = i + 1u) {
    u32 ci = (ar == AR_INLINE2) ? ((i == 0u) ? ws.nodes[tid].a0 : ws.nodes[tid].a1)
                                : ws.pool[ws.nodes[tid].a0 + i];
    if (ci >= ws.n_nodes) { return false; }
    u32 cop = ws.nodes[ci].op_ar & 0xFFFFu;
    u32 car = ws.nodes[ci].op_ar >> 16;
    if (cop == NOP_NOT && car == AR_INLINE1) {
      if (!pc_is_pure_bool_atom(ws, ws.nodes[ci].a0)) { return false; }
    } else if (!pc_is_pure_bool_atom(ws, ci)) {
      return false;
    }
  }
  return true;
}

static bool pc_emit_pure_or_clause(PropCloseWs & ws, u32 or_tid, u32 step_sid) {
  u32 ar = ws.nodes[or_tid].op_ar >> 16;
  u32 clen = (ar == AR_INLINE2) ? 2u : ws.nodes[or_tid].a1;
  if (clen < 2u || clen > ws.cap_tmp_cl) { return false; }
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 dk = (ar == AR_INLINE2) ? ((k == 0u) ? ws.nodes[or_tid].a0 : ws.nodes[or_tid].a1)
                                : ws.pool[ws.nodes[or_tid].a0 + k];
    ws.tmp_cl[k] = pc_term_to_lit(ws, dk);
  }
  ws.cur_cl_step = step_sid;
  pc_add_clause(ws, ws.tmp_cl, clen);
  return ws.oom == 0u;
}

static bool pc_replay_fe_steps(PropCloseWs & ws, const u8 *in_cert, u64 c_step_off,
                               u32 n_steps_in, u32 sw_in) {
  u64 c_step_end = c_step_off + static_cast<u64>(sw_in) * 4ULL;
  u64 spos = c_step_off;
  for (u32 s = 0u; s < n_steps_in && ws.oom == 0u; s = s + 1u) {
    if (spos + 16ULL > c_step_end) { return false; }
    u32 opc = read_u32_le(in_cert, spos) & 0xFFFFu;
    u32 concl = read_u32_le(in_cert, spos + 4ULL);
    u32 np = read_u32_le(in_cert, spos + 8ULL);
    u32 na = read_u32_le(in_cert, spos + 12ULL);
    u64 body_b = static_cast<u64>(np + na) * 4ULL;
    if (concl >= ws.n_nodes || body_b > c_step_end - (spos + 16ULL)) { return false; }
    ws.in_fact_tid[s] = concl;
    u32 cop = ws.nodes[concl].op_ar & 0xFFFFu;
    u32 car = ws.nodes[concl].op_ar >> 16;
    if (opc == STEP_OP_ASSUME && np == 0u && na == 1u) {
      ws.tmp_args[0] = read_u32_le(in_cert, spos + 16ULL);
      pc_emit_step(ws, STEP_OP_ASSUME, concl, ws.tmp_args, 1u);
      u32 step_sid = ws.n_steps - 1u;
      ws.in_fact_step[s] = step_sid;
      if (concl == ws.false_tid) { ws.has_false_fact = 1u; return true; }
      if (cop != NOP_BOOL_TRUE && cop != NOP_AND) {
        if (pc_is_pure_clause_or(ws, concl)) {
          if (!pc_emit_pure_or_clause(ws, concl, step_sid)) { return false; }
        } else {
          ws.tmp_cl[0] = pc_term_to_lit(ws, concl);
          ws.cur_cl_step = step_sid;
          pc_add_clause(ws, ws.tmp_cl, 1u);
        }
      }
    } else if (opc == STEP_OP_AND_ELIM && np == 1u && na == 1u) {
      u32 afact = read_u32_le(in_cert, spos + 16ULL);
      if (afact >= s) { return false; }
      ws.tmp_args[0] = ws.in_fact_tid[afact];
      ws.tmp_args[1] = read_u32_le(in_cert, spos + 20ULL);
      ws.cur_step_dep = ws.in_fact_step[afact];
      pc_emit_step(ws, STEP_OP_CNF_AND_POS, concl, ws.tmp_args, 2u);
      u32 step_sid = ws.n_steps - 1u;
      ws.in_fact_step[s] = step_sid;
      if (concl == ws.false_tid) { ws.has_false_fact = 1u; return true; }
      if (cop != NOP_BOOL_TRUE) {
        if (pc_is_pure_clause_or(ws, concl)) {
          if (!pc_emit_pure_or_clause(ws, concl, step_sid)) { return false; }
        } else {
          ws.tmp_cl[0] = pc_term_to_lit(ws, concl);
          ws.cur_cl_step = step_sid;
          pc_add_clause(ws, ws.tmp_cl, 1u);
        }
      }
    } else if (opc >= STEP_OP_CNF_AND_POS && opc <= STEP_OP_CNF_ITE_NEG3 && cop == NOP_OR) {
      u32 clen = (car == AR_INLINE2) ? 2u : ((car == AR_POOLED) ? ws.nodes[concl].a1 : 0u);
      if (clen < 2u || clen > ws.cap_tmp_cl) { return false; }
      for (u32 k = 0u; k < clen; k = k + 1u) {
        u32 dk = (car == AR_INLINE2) ? ((k == 0u) ? ws.nodes[concl].a0 : ws.nodes[concl].a1)
                                     : ws.pool[ws.nodes[concl].a0 + k];
        if ((ws.nodes[dk].op_ar & 0xFFFFu) == NOP_NOT && (ws.nodes[dk].op_ar >> 16) == AR_INLINE1) {
          u32 in1 = ws.nodes[dk].a0;
          if ((ws.nodes[in1].op_ar & 0xFFFFu) == NOP_NOT &&
              (ws.nodes[in1].op_ar >> 16) == AR_INLINE1) {
            pc_ensure_not_alias(ws, ws.nodes[in1].a0, in1, dk);
          }
        }
      }
      for (u32 k = 0u; k < clen; k = k + 1u) {
        u32 dk = (car == AR_INLINE2) ? ((k == 0u) ? ws.nodes[concl].a0 : ws.nodes[concl].a1)
                                     : ws.pool[ws.nodes[concl].a0 + k];
        ws.tmp_cl[k] = pc_term_to_lit(ws, dk);
      }
      pc_emit_step(ws, opc, concl, nullptr, 0u);
      ws.in_fact_step[s] = ws.n_steps - 1u;
      pc_add_clause(ws, ws.tmp_cl, clen);
    } else {
      return false;
    }
    spos = spos + 16ULL + body_b;
  }
  return ws.oom == 0u;
}

static u64 pc_init_prop_ws(const u8 *fe_ptr, u64 fe_len, ProbView & pv, PropCloseWs & ws,
                           u8 *wbase, u64 work_avail) {
  if (fe_len < 104ULL) { return 0ULL; }
  if (read_u32_le(fe_ptr, 0ULL) != 1u || read_u32_le(fe_ptr, 4ULL) != 0u ||
      read_u32_le(fe_ptr, 40ULL) != 0u || read_u32_le(fe_ptr, 84ULL) != 0u) {
    return 0ULL;
  }
  u64 p_off = static_cast<u64>(read_u32_le(fe_ptr, 48ULL));
  u64 p_len = static_cast<u64>(read_u32_le(fe_ptr, 52ULL));
  u64 c_off = static_cast<u64>(read_u32_le(fe_ptr, 56ULL));
  u64 c_len = static_cast<u64>(read_u32_le(fe_ptr, 60ULL));
  if (p_off + p_len > fe_len || c_off + c_len > fe_len || c_len < 64ULL) { return 0ULL; }
  if (!parse_and_validate_prob(fe_ptr + p_off, p_len, pv)) { return 0ULL; }
  const u8 *ic = fe_ptr + c_off;
  if (read_u32_le(ic, 0ULL) != CPC_CERT_MAGIC || read_u32_le(ic, 4ULL) != CPC_WIRE_VERSION ||
      read_u32_le(ic, 8ULL) != 0u || read_u32_le(ic, 12ULL) != 0u ||
      read_u32_le(ic, 24ULL) != 0u) {
    return 0ULL;
  }
  u32 nn_x = read_u32_le(ic, 16ULL); u32 np_x = read_u32_le(ic, 20ULL);
  u32 ns_in = read_u32_le(ic, 28ULL); u32 sw_in = read_u32_le(ic, 32ULL);
  u32 ab_in = read_u32_le(ic, 44ULL);
  u64 nx_off = 64ULL;
  u64 px_off = align8_u64(nx_off + static_cast<u64>(nn_x) * 16ULL);
  u64 st_off = align8_u64(px_off + static_cast<u64>(np_x) * 4ULL);
  u64 ax_off = align8_u64(st_off + static_cast<u64>(sw_in) * 4ULL);
  if (ax_off + static_cast<u64>(ab_in) > c_len || (ab_in & 7u) != 0u) { return 0ULL; }

  u32 max_cl_len = 256u;
  u32 n_dbl = 0u;
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    u32 op = pv.node_op(i); u32 ar = pv.node_ar(i);
    if (op == NOP_OR && ar == AR_POOLED && pv.node_a1(i) > max_cl_len) {
      max_cl_len = pv.node_a1(i);
    }
    if (op == NOP_NOT && ar == AR_INLINE1 && pv.node_a0(i) < pv.n_nodes &&
        pv.node_op(pv.node_a0(i)) == NOP_NOT) {
      n_dbl = n_dbl + 1u;
    }
  }
  for (u32 i = 0u; i < nn_x; i = i + 1u) {
    u64 no = nx_off + static_cast<u64>(i) * 16ULL;
    u32 a0 = read_u32_le(ic, no); u32 a1 = read_u32_le(ic, no + 4ULL);
    u32 oa = read_u32_le(ic, no + 8ULL);
    u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
    if (op == NOP_OR && ar == AR_POOLED && a1 > max_cl_len) { max_cl_len = a1; }
    if (op == NOP_NOT && ar == AR_INLINE1 && a0 < pv.n_nodes + i) {
      u32 cop = (a0 < pv.n_nodes)
        ? pv.node_op(a0)
        : (read_u32_le(ic, nx_off + static_cast<u64>(a0 - pv.n_nodes) * 16ULL + 8ULL) & 0xFFFFu);
      if (cop == NOP_NOT) { n_dbl = n_dbl + 1u; }
    }
  }
  u32 fe_nc = read_u32_le(fe_ptr, 32ULL);
  u32 fe_dlen = read_u32_le(fe_ptr, 68ULL);
  u32 base_nn = pv.n_nodes + nn_x;
  u32 base_np = pv.n_pool + np_x;
  u32 base_nv = ab_in / 8u;
  u32 base_nc = (fe_nc > ns_in) ? fe_nc : ns_in;
  ws.cap_tmp_cl = max_cl_len;
  ws.cap_nodes = base_nn + (base_nn >> 3) + n_dbl * 8u + 256u;
  ws.cap_pool = base_np + (base_np >> 3) + n_dbl * 6u + 256u;
  ws.cap_vars = base_nv + (base_nv >> 3) + n_dbl * 4u + 256u;
  ws.cap_tid_map = ws.cap_nodes;
  ws.cap_step_words = sw_in + (sw_in >> 3) + n_dbl * 32u + 512u;
  ws.cap_clauses = base_nc + (base_nc >> 3) + n_dbl * 6u + 256u;
  ws.cap_steps = ws.cap_clauses;
  u32 est_lits = (fe_dlen >> 1) + ns_in * 2u;
  if (base_np + ns_in * 2u > est_lits) { est_lits = base_np + ns_in * 2u; }
  ws.cap_cl_lits = est_lits + n_dbl * 16u + 512u;

  u64 cur = align8_u64(static_cast<u64>(sizeof(ProbView))) +
            align8_u64(static_cast<u64>(sizeof(PropCloseWs)));
  u64 b_nd = align8_u64(static_cast<u64>(ws.cap_nodes) * 16ULL);
  u64 b_pl = align8_u64(static_cast<u64>(ws.cap_pool) * 4ULL);
  u64 b_lm = align8_u64(static_cast<u64>(ws.cap_vars) * 4ULL);
  u64 b_tm = align8_u64(static_cast<u64>(ws.cap_tid_map) * 4ULL);
  u64 b_if = align8_u64(static_cast<u64>(ns_in + 2u) * 4ULL);
  u64 b_sw = align8_u64(static_cast<u64>(ws.cap_step_words) * 4ULL);
  u64 b_so = align8_u64(static_cast<u64>(ws.cap_steps + 2u) * 4ULL);
  u64 b_co = align8_u64(static_cast<u64>(ws.cap_clauses) * 4ULL);
  u64 b_cl = align8_u64(static_cast<u64>(ws.cap_cl_lits) * 4ULL);
  u64 b_tc = align8_u64(static_cast<u64>(ws.cap_tmp_cl) * 4ULL);
  u64 ws_end = cur + b_nd + b_pl + b_lm + b_tm + 2ULL * b_if + b_sw +
               2ULL * b_so + 3ULL * b_co + b_cl + b_tc + 64ULL;
  if (work_avail <= ws_end + 8192ULL) { return 0ULL; }
  ws.nodes        = reinterpret_cast<NodeRec *>(wbase + cur); cur = cur + b_nd;
  ws.pool         = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_pl;
  ws.lit_map_tid  = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_lm;
  ws.tid_to_var   = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_tm;
  ws.in_fact_tid  = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_if;
  ws.in_fact_step = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_if;
  ws.step_words   = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_sw;
  ws.step_off     = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_so;
  ws.step_dep     = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_so;
  ws.cl_off       = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_co;
  ws.cl_len       = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_co;
  ws.cl_step      = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_co;
  ws.cl_lits      = reinterpret_cast<i32 *>(wbase + cur);     cur = cur + b_cl;
  ws.tmp_cl       = reinterpret_cast<i32 *>(wbase + cur);     cur = cur + b_tc;
  ws.tmp_args     = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + 64ULL;

  for (u32 i = 0u; i < ws.cap_tid_map; i = i + 1u) { ws.tid_to_var[i] = 0u; }
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    ws.nodes[i].a0 = pv.node_a0(i); ws.nodes[i].a1 = pv.node_a1(i);
    ws.nodes[i].op_ar = pv.node_op_ar(i); ws.nodes[i].sort_id = pv.node_sort(i);
  }
  for (u32 i = 0u; i < nn_x; i = i + 1u) {
    u64 no = nx_off + static_cast<u64>(i) * 16ULL;
    u32 a0 = read_u32_le(ic, no); u32 oa = read_u32_le(ic, no + 8ULL);
    if ((oa >> 16) == AR_POOLED || (oa >> 16) == AR_SYMAPP) { a0 = a0 + pv.n_pool; }
    ws.nodes[pv.n_nodes + i].a0 = a0;
    ws.nodes[pv.n_nodes + i].a1 = read_u32_le(ic, no + 4ULL);
    ws.nodes[pv.n_nodes + i].op_ar = oa;
    ws.nodes[pv.n_nodes + i].sort_id = read_u32_le(ic, no + 12ULL);
  }
  for (u32 i = 0u; i < pv.n_pool; i = i + 1u) { ws.pool[i] = pv.get_pool(i); }
  for (u32 i = 0u; i < np_x; i = i + 1u) {
    ws.pool[pv.n_pool + i] = read_u32_le(ic, px_off + static_cast<u64>(i) * 4ULL);
  }
  ws.n_nodes = base_nn; ws.n_pool = base_np; ws.n_vars = base_nv;
  ws.n_steps = 0u; ws.n_step_words = 0u; ws.n_clauses = 0u; ws.n_cl_lits = 0u;
  ws.n_alias_added = 0u; ws.cur_step_dep = CPC_NONE_ID; ws.cur_cl_step = 0u;
  ws.step_off[0] = 0u;
  ws.has_false_fact = 0u; ws.oom = 0u; ws.bool_sid = CPC_NONE_ID;
  for (u32 s = 0u; s < pv.n_sorts; s = s + 1u) {
    if (pv.sort_kind(s) == SORT_BOOL) { ws.bool_sid = s; break; }
  }
  if (ws.bool_sid == CPC_NONE_ID) { return 0ULL; }
  ws.false_tid = pc_add_node(ws, 0u, 0u, NOP_BOOL_FALSE, AR_INLINE0, ws.bool_sid);
  for (u32 v = 1u; v <= ws.n_vars; v = v + 1u) {
    u64 lo = ax_off + static_cast<u64>(v - 1u) * 8ULL;
    u32 vid = read_u32_le(ic, lo); u32 tid = read_u32_le(ic, lo + 4ULL);
    if (vid != v || tid >= ws.n_nodes) { return 0ULL; }
    ws.lit_map_tid[v] = tid; ws.tid_to_var[tid] = v;
  }
  if (!pc_replay_fe_steps(ws, ic, st_off, ns_in, sw_in)) { return 0ULL; }
  return cur;
}

extern \"C\" u64 sundance_prop_close_frontend(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                              u8 *out_ptr, u64 out_cap,
                                              u8 *work_ptr, u64 work_cap) {
  if (fe_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 fe_len = fe_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(fe_len_and_fuel >> 32);
  u64 eff_fuel = (f32 == 0u) ? DEFAULT_SOLVE_FUEL : static_cast<u64>(f32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 hdr_sz = align8_u64(static_cast<u64>(sizeof(ProbView))) +
               align8_u64(static_cast<u64>(sizeof(PropCloseWs)));
  if (out_cap < 128ULL || out_cap > 0xFFFFFFFFULL || work_cap <= pad + hdr_sz + 16384ULL) {
    return 0ULL;
  }
  u8 *wbase = work_ptr + pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  PropCloseWs *ws = reinterpret_cast<PropCloseWs *>(
      wbase + align8_u64(static_cast<u64>(sizeof(ProbView))));
  u64 cur = pc_init_prop_ws(fe_ptr, fe_len, *pv, *ws, wbase, work_cap - pad);
  if (cur == 0ULL) { return 0ULL; }
  u8 *sub_w = wbase + cur; u64 sub_wcap = (work_cap - pad) - cur;

  u64 out_plen = pc_serialize_merged_prob(*pv, *ws, out_ptr + 32ULL, out_cap - 32ULL);
  if (out_plen == 0ULL) { return 0ULL; }
  u64 pay_off = align8_u64(32ULL + out_plen);
  for (u64 z = 32ULL + out_plen; z < pay_off && z < out_cap; z = z + 1ULL) { out_ptr[z] = 0u; }
  if (pay_off >= out_cap) { return 0ULL; }
  u8 *pay_dst = out_ptr + pay_off; u64 pay_cap = out_cap - pay_off;

  if (ws->has_false_fact != 0u) {
    u64 c_total = align8_u64(64ULL + static_cast<u64>(ws->n_step_words) * 4ULL);
    if (c_total > pay_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < c_total; z = z + 1ULL) { pay_dst[z] = 0u; }
    write_u32_le(pay_dst, 0ULL, CPC_CERT_MAGIC); write_u32_le(pay_dst, 4ULL, CPC_WIRE_VERSION);
    write_u32_le(pay_dst, 28ULL, ws->n_steps);   write_u32_le(pay_dst, 32ULL, ws->n_step_words);
    for (u32 i = 0u; i < ws->n_step_words; i = i + 1u) {
      write_u32_le(pay_dst, 64ULL + static_cast<u64>(i) * 4ULL, ws->step_words[i]);
    }
    pc_write_scpr_hdr(out_ptr, 20u | (1u << 16), static_cast<u32>(out_plen),
                      static_cast<u32>(pay_off), static_cast<u32>(c_total), ws->n_steps);
    return 20ULL;
  }
  if (ws->n_clauses == 0u) {
    u64 mlen = pc_write_sym_satm(*pv, *ws, nullptr, 0ULL, pay_dst, pay_cap);
    if (mlen == 0ULL) { return 0ULL; }
    pc_write_scpr_hdr(out_ptr, 10u, static_cast<u32>(out_plen),
                      static_cast<u32>(pay_off), static_cast<u32>(mlen), 0u);
    return 10ULL;
  }

  u32 fe_nv = read_u32_le(fe_ptr, 28ULL);
  u32 fe_nc = read_u32_le(fe_ptr, 32ULL);
  u64 fe_doff = static_cast<u64>(read_u32_le(fe_ptr, 64ULL));
  u64 fe_dlen = static_cast<u64>(read_u32_le(fe_ptr, 68ULL));
  const u8 *dm_buf = nullptr;
  u64 dm_len = 0ULL;
  u8 *lr_buf = nullptr;
  u64 lr_cap = 0ULL;
  u8 *k_work = nullptr;
  u64 k_wcap = 0ULL;
  if (ws->n_alias_added == 0u && ws->n_vars == fe_nv && ws->n_clauses == fe_nc &&
      fe_doff >= 104ULL && fe_dlen > 0ULL && fe_doff <= fe_len &&
      fe_dlen <= fe_len - fe_doff) {
    dm_buf = fe_ptr + fe_doff;
    dm_len = fe_dlen;
    lr_cap = align8_u64(sub_wcap >> 2);
    if (lr_cap < 256ULL || sub_wcap <= lr_cap + 4096ULL) { return 0ULL; }
    lr_buf = sub_w;
    k_work = sub_w + lr_cap;
    k_wcap = sub_wcap - lr_cap;
  } else {
    u64 dm_cap = align8_u64(sub_wcap >> 3);
    lr_cap = align8_u64(sub_wcap >> 3);
    if (dm_cap < 256ULL || sub_wcap <= dm_cap + lr_cap + 4096ULL) { return 0ULL; }
    u8 *dm_mut = sub_w;
    lr_buf = sub_w + dm_cap;
    k_work = lr_buf + lr_cap;
    k_wcap = sub_wcap - dm_cap - lr_cap;
    dm_len = pc_write_dimacs(*ws, dm_mut, dm_cap);
    if (dm_len == 0ULL) { return 0ULL; }
    dm_buf = dm_mut;
  }
  u64 rc = kissat_solve_bytes(dm_buf, dm_len, k_work, k_wcap, eff_fuel);
  if (rc == 10ULL) {
    const u8 *kh = k_work + KISSAT_M6_EXT_BYTES;
    u64 kmv = read_u64_le(kh, 0ULL);
    const i8 *vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
    u64 mlen = pc_write_sym_satm(*pv, *ws, vals, kmv, pay_dst, pay_cap);
    if (mlen == 0ULL) { return 0ULL; }
    pc_write_scpr_hdr(out_ptr, 10u, static_cast<u32>(out_plen),
                      static_cast<u32>(pay_off), static_cast<u32>(mlen), 0u);
    return 10ULL;
  }
  if (rc != 20ULL) { return 0ULL; }

  u64 pk_lrcap = (lr_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : lr_cap) |
                 (static_cast<u64>(f32) << 32);
  u64 lr_len = capture_binary_lrat_fueled(dm_buf, dm_len, lr_buf, pk_lrcap, k_work, k_wcap);
  if (lr_len == 0ULL || lr_len > 0xFFFFFFFFULL ||
      lrat_check_bytes(dm_buf, dm_len, lr_buf, lr_len, k_work, k_wcap) != 1ULL) {
    return 0ULL;
  }
  u64 pk_pay = lr_len | (pay_cap << 32);
  u64 c_tot = 0ULL;
  if (ws->n_clauses > 256u) {
    c_tot = pc_trim_emit_sub_lrat(*ws, lr_buf, pk_pay, pay_dst, k_work, k_wcap);
  }
  if (c_tot == 0ULL) {
    c_tot = pc_emit_sub_lrat_cert(*ws, dm_buf, dm_len, lr_buf, pk_pay, pay_dst);
  }
  if (c_tot == 0ULL) { return 0ULL; }
  pc_write_scpr_hdr(out_ptr, 20u | (1u << 16), static_cast<u32>(out_plen),
                    static_cast<u32>(pay_off), static_cast<u32>(c_tot),
                    read_u32_le(pay_dst, 28ULL));
  return 20ULL;
}

} // namespace sundance::bv
"

end

end LeanQbe.T.Examples.Sundance.Src.KissatBridge
