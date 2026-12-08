/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Sundance.Src.Cnf
public import LeanQbe.T.Examples.Sundance.Src.BvLower
public import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Sundance.Src.Cnf
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.KissatBridge`: `C0++` SAT/BV Backend Adapter & `StepOp` Certificate Router

Links Sundance's `C0++` `QF_BV` pipeline (`BvLower` + `BvPolyEmit`) directly to LeanQbe's verified
backends (`Bitblast.bv_solve_bytes`, `GrindCheckers.BvPoly.bvpoly_check_bytes`,
`Kissat.kissat_solve_bytes`, and `LratBytes.lrat_check_bytes`):

1. **Strict `StepOp` Disambiguation (`sundance_bv_verify_step`)**: routes sub-certificates strictly
   by `StepHeader.opc` (`StepOp.subBvp = 0x0085` -> 64-bit `bvpoly_check_bytes`,
   `StepOp.subArt = 0x0088` -> 32-bit `bv_solve_bytes == 20`,
   `StepOp.subLrat = 0x0083` -> `lrat_check_bytes == 1`), NEVER sniffing `"BVP1"` magic bytes!
2. **End-to-End `QF_BV` Solver (`sundance_bv_solve_prob`)**: tries `BvPolyEmit` fast-path (`0x0085`)
   first (self-checked by `bvpoly_check_bytes`), falling through to `BvLower` + `bv_solve_bytes`
   (`0x0088` `CPCP` certificate on `20 = UNSAT`, or `"BVMD"` concrete `BitVec w` model extracted
   from `BVHdr` + `Kissat` `FullHdr.values` on `10 = SAT`).
3. **SAT + Binary `LRAT` Capture (`sundance_sat_solve_dimacs`)**: drives `kissat_solve_bytes` and,
   on UNSAT, captures a 1-UIP RUP binary LRAT proof verified by `lrat_check_bytes == 1` (`0x0083`).

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports; private
`import LeanQbe.T.Frontend.C0.Cpp.Elab` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.KissatBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Sundance.Src.BvLower
open LeanQbe.T.Examples.Sundance.Src.BvPolyEmit

@[expose] public section

/-! ## 1. Internal `LRAT` Capture & `Kissat` Model Header (`sundance_kissat_bridge.hpp`) -/

cpp0_header! "sundance_kissat_bridge.hpp" "
#ifndef SUNDANCE_KISSAT_BRIDGE_HPP
#define SUNDANCE_KISSAT_BRIDGE_HPP

#include \"sundance_bv_types.hpp\"

namespace sundance::bv {

static constexpr u64 BV_TRIVIAL_SAT_SENTINEL = 0x4256545249565341ULL;
static constexpr u64 KISSAT_M6_EXT_BYTES     = 2304ULL;
static constexpr u64 KISSAT_VALUES_OFF       = 64ULL;
static constexpr u64 DEFAULT_SOLVE_FUEL      = 4000000ULL;
static constexpr u32 SCPR_RES_MAGIC          = 0x52504353u; // \"SCPR\" LE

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
  u32 *lit_map_tid, *tid_to_var, *in_fact_tid, *step_words, *cl_off, *cl_len, *tmp_args;
  i32 *cl_lits, *tmp_cl;
  u32 n_nodes, cap_nodes, n_pool, cap_pool, n_vars, cap_vars, cap_tid_map;
  u32 n_steps, n_step_words, cap_step_words, n_clauses, cap_clauses, n_cl_lits, cap_cl_lits;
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
  u32 *cl_off;
  u32 *cl_len;
  i32 *lit_pool;
  i8  *vals;       // 1..mv: 0 unassigned, 1 true, -1 false
  u32 *var_lvl;    // 1..mv
  u32 *var_rsn;    // 1..mv: 0 decision, >0 clause id
  u8  *seen;       // 1..mv
  u8  *res_d;      // 1..mv
  i32 *trail;      // 0..mv
  i32 *learned;    // 0..mv
  u8  *prf_out;
  u64 prf_pos;
  u64 prf_cap;
  u64 parse_pos;
  u32 oom;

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
    vals[v] = (lit > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
    var_lvl[v] = lvl;
    var_rsn[v] = rsn;
    trail[trail_len] = lit;
    trail_len = trail_len + 1u;
  }
};

static inline u32 abs_lit32(i32 lit) {
  return static_cast<u32>((lit > 0) ? lit : -lit);
}

static inline bool is_ascii_ws(u8 c) {
  return c == 32u || (c >= 9u && c <= 13u);
}

} // namespace sundance::bv

#endif
"

/-! ## 2. Iterative 1-UIP Binary `LRAT` Prover for DIMACS UNSAT (`kissat_lrat_cap`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_lrat_cap "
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

u32 lrat_bcp(LratCapCtx & g) {
  while (true) {
    bool prop_any = false;
    for (u32 cid = 1u; cid < g.next_cid; cid = cid + 1u) {
      u32 off = g.cl_off[cid];
      u32 len = g.cl_len[cid];
      bool sat = false;
      u32 open_cnt = 0u;
      i32 open_lit = 0;
      for (u32 k = 0u; k < len; k = k + 1u) {
        i32 lit = g.lit_pool[off + k];
        i8 lv = g.lit_val(lit);
        if (lv > static_cast<i8>(0)) {
          sat = true;
          break;
        }
        if (lv == static_cast<i8>(0)) {
          open_cnt = open_cnt + 1u;
          open_lit = lit;
        }
      }
      if (sat) { continue; }
      if (open_cnt == 0u) { return cid; }
      if (open_cnt == 1u) {
        g.assign_lit(open_lit, g.dec_lvl, cid);
        prop_any = true;
      }
    }
    if (!prop_any) { return 0u; }
  }
}

bool lrat_analyze_and_emit(LratCapCtx & g, u32 confl_cid) {
  for (u32 v = 1u; v <= g.mv; v = v + 1u) {
    g.seen[v] = 0u;
    g.res_d[v] = 0u;
  }
  u32 coff = g.cl_off[confl_cid];
  u32 clen = g.cl_len[confl_cid];
  if (g.dec_lvl == 0u) {
    for (u32 k = 0u; k < clen; k = k + 1u) {
      g.seen[abs_lit32(g.lit_pool[coff + k])] = 1u;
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
          g.seen[abs_lit32(g.lit_pool[roff + j])] = 1u;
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
    return g.oom == 0u;
  }
  u32 open_d = 0u;
  for (u32 k = 0u; k < clen; k = k + 1u) {
    u32 v = abs_lit32(g.lit_pool[coff + k]);
    if (g.seen[v] == 0u) {
      g.seen[v] = 1u;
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
          g.seen[qv] = 1u;
          if (g.var_lvl[qv] == g.dec_lvl) { open_d = open_d + 1u; }
        }
      }
    }
  }
  if (uip_lit == 0) { return false; }
  u32 zt = g.trail_len;
  while (zt > 0u) {
    zt = zt - 1u;
    u32 v = abs_lit32(g.trail[zt]);
    if (g.var_lvl[v] == 0u && g.seen[v] != 0u && g.var_rsn[v] != 0u) {
      u32 roff = g.cl_off[g.var_rsn[v]];
      u32 rlen = g.cl_len[g.var_rsn[v]];
      for (u32 j = 0u; j < rlen; j = j + 1u) {
        u32 qv = abs_lit32(g.lit_pool[roff + j]);
        if (g.var_lvl[qv] == 0u) { g.seen[qv] = 1u; }
      }
    }
  }
  g.learned[0] = -uip_lit;
  g.learned_len = 1u;
  u32 bt_lvl = 0u;
  for (u32 t = 0u; t < g.trail_len; t = t + 1u) {
    i32 tlit = g.trail[t];
    u32 v = abs_lit32(tlit);
    u32 lv = g.var_lvl[v];
    if (g.seen[v] != 0u && lv > 0u && lv < g.dec_lvl) {
      g.learned[g.learned_len] = -tlit;
      g.learned_len = g.learned_len + 1u;
      if (lv > bt_lvl) { bt_lvl = lv; }
    }
  }
  if (g.next_cid >= g.max_clauses ||
      static_cast<u64>(g.pool_len) + static_cast<u64>(g.learned_len) >
          static_cast<u64>(g.pool_cap)) {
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
    if ((g.var_lvl[v] == 0u && g.seen[v] != 0u) ||
        (g.var_lvl[v] == g.dec_lvl && g.res_d[v] != 0u)) {
      g.emit_leb128(static_cast<u64>(rsn) << 1);
    }
  }
  g.emit_leb128(static_cast<u64>(confl_cid) << 1);
  g.emit_byte(0u);
  if (g.oom != 0u) { return false; }
  g.cl_off[new_cid] = g.pool_len;
  g.cl_len[new_cid] = g.learned_len;
  for (u32 j = 0u; j < g.learned_len; j = j + 1u) {
    g.lit_pool[g.pool_len + j] = g.learned[j];
  }
  g.pool_len = g.pool_len + g.learned_len;
  while (g.trail_len > 0u) {
    i32 top_lit = g.trail[g.trail_len - 1u];
    u32 tv = abs_lit32(top_lit);
    if (g.var_lvl[tv] <= bt_lvl) { break; }
    g.vals[tv] = static_cast<i8>(0);
    g.var_lvl[tv] = 0u;
    g.var_rsn[tv] = 0u;
    g.trail_len = g.trail_len - 1u;
  }
  g.dec_lvl = bt_lvl;
  g.assign_lit(-uip_lit, bt_lvl, new_cid);
  return true;
}

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap) {
  u64 prf_cap = prf_cap_and_fuel & 0xFFFFFFFFULL;
  u32 max_steps = static_cast<u32>(prf_cap_and_fuel >> 32);
  if (max_steps == 0u) { max_steps = 262144u; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap < pad + static_cast<u64>(sizeof(LratCapCtx)) + 2048ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  LratCapCtx *g = reinterpret_cast<LratCapCtx *>(wbase);
  u64 off = align8_u64(static_cast<u64>(sizeof(LratCapCtx)));
  u32 max_v = 4096u;
  u32 max_c = 16384u;
  u64 v_i8_b  = align8_u64(static_cast<u64>(max_v + 2u));
  u64 v_u32_b = align8_u64(static_cast<u64>(max_v + 2u) * 4ULL);
  u64 c_u32_b = align8_u64(static_cast<u64>(max_c) * 4ULL);
  u64 fixed = off + 3ULL * v_i8_b + 4ULL * v_u32_b + 2ULL * c_u32_b;
  if (avail <= fixed || avail - fixed < 1024ULL) { return 0ULL; }
  g->vals     = reinterpret_cast<i8 *>(wbase + off);  off = off + v_i8_b;
  g->seen     = wbase + off;                          off = off + v_i8_b;
  g->res_d    = wbase + off;                          off = off + v_i8_b;
  g->var_lvl  = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->var_rsn  = reinterpret_cast<u32 *>(wbase + off); off = off + v_u32_b;
  g->trail    = reinterpret_cast<i32 *>(wbase + off); off = off + v_u32_b;
  g->learned  = reinterpret_cast<i32 *>(wbase + off); off = off + v_u32_b;
  g->cl_off   = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32_b;
  g->cl_len   = reinterpret_cast<u32 *>(wbase + off); off = off + c_u32_b;
  g->lit_pool = reinterpret_cast<i32 *>(wbase + off);
  g->pool_cap = static_cast<u32>((avail - off) >> 2);
  g->max_clauses = max_c;
  g->prf_out = prf_out;
  g->prf_pos = 0ULL;
  g->prf_cap = prf_cap;
  g->oom = 0u;
  if (!parse_dimacs_for_lrat(*g, cnf_ptr, cnf_len) || g->mv > max_v) { return 0ULL; }
  for (u32 v = 0u; v <= g->mv; v = v + 1u) {
    g->vals[v] = static_cast<i8>(0);
    g->var_lvl[v] = 0u;
    g->var_rsn[v] = 0u;
  }
  g->trail_len = 0u;
  g->dec_lvl = 0u;
  for (u32 step = 0u; step < max_steps; step = step + 1u) {
    u32 confl = lrat_bcp(*g);
    if (confl != 0u) {
      bool was_lvl0 = (g->dec_lvl == 0u);
      if (!lrat_analyze_and_emit(*g, confl)) { return 0ULL; }
      if (was_lvl0) { return g->prf_pos; }
    } else {
      u32 pick = 0u;
      for (u32 v = 1u; v <= g->mv; v = v + 1u) {
        if (g->vals[v] == static_cast<i8>(0)) { pick = v; break; }
      }
      if (pick == 0u) { return 0ULL; }
      g->dec_lvl = g->dec_lvl + 1u;
      g->assign_lit(static_cast<i32>(pick), g->dec_lvl, 0u);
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

/-! ## 3. `StepOp` Router, `CPCP` Framing & Unified Backend Bridge (`kissat_bridge`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_bridge "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 bv_solve_bytes(const u8 *prog_ptr, u64 prog_len,
                     u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 bvpoly_check_bytes(const u8 *prob, u64 plen, const u8 *cert, u64 clen,
                         u8 *work, u64 wlen);
  u64 kissat_solve_bytes(const u8 *cnf_ptr, u64 cnf_len,
                         u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
  u64 sundance_bv_lower_prob(const u8 *prob_ptr, u64 prob_len,
                             u8 *out_ptr, u64 out_cap,
                             u8 *work_ptr, u64 work_cap);
  u64 sundance_bvpoly_try_emit(const u8 *prob_ptr, u64 prob_len,
                               u8 *out_ptr, u64 out_cap,
                               u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {

u64 skip_dimacs_ws(const u8 *buf, u64 pos, u64 end);
bool parse_dimacs_for_lrat(LratCapCtx & g, const u8 *cnf, u64 cnf_len);
u64 capture_binary_lrat(const u8 *cnf_ptr, u64 cnf_len,
                        u8 *prf_out, u64 prf_cap,
                        u8 *work_ptr, u64 work_cap);
u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap);
u32 kb_classify_bv_prob(ProbView const & pv, u8 *reach);
u32 kb_extract_bvp64_vmap(ProbView const & pv, u32 width,
                          u8 *scr, u64 scr_cap, u32 *out_vmap17);

// STRICT StepOp DISPATCHER: routes strictly on (step_opc_flags & 0xFFFFu) with flags == 0,
// NEVER by sniffing \"BVP1\" (0x31505642) magic bytes!
extern \"C\" u64 sundance_bv_verify_step(u32 step_opc_flags,
                                         const u8 *aux_ptr, u64 aux_len,
                                         u8 *work_ptr, u64 work_cap, u64 fuel) {
  if (aux_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  if ((step_opc_flags >> 16) != 0u) { return 0ULL; }
  u32 opc = step_opc_flags & 0xFFFFu;
  u64 eff_fuel = (fuel == 0ULL) ? DEFAULT_SOLVE_FUEL : fuel;
  if (opc == STEP_OP_SUB_BVP) {
    if (aux_len < 16ULL) { return 0ULL; }
    u64 plen = read_u64_le(aux_ptr, 0ULL);
    u64 clen = read_u64_le(aux_ptr, 8ULL);
    if (plen > aux_len - 16ULL || clen != aux_len - 16ULL - plen) { return 0ULL; }
    u64 rc = bvpoly_check_bytes(aux_ptr + 16ULL, plen, aux_ptr + 16ULL + plen, clen,
                                work_ptr, work_cap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }
  if (opc == STEP_OP_SUB_ART) {
    u64 rc = bv_solve_bytes(aux_ptr, aux_len, work_ptr, work_cap, eff_fuel);
    return (rc == 20ULL) ? 1ULL : 0ULL;
  }
  if (opc == STEP_OP_SUB_LRAT) {
    if (aux_len < 16ULL) { return 0ULL; }
    u64 dlen = read_u64_le(aux_ptr, 0ULL);
    u64 llen = read_u64_le(aux_ptr, 8ULL);
    if (dlen > aux_len - 16ULL || llen != aux_len - 16ULL - dlen) { return 0ULL; }
    u64 rc = lrat_check_bytes(aux_ptr + 16ULL, dlen, aux_ptr + 16ULL + dlen, llen,
                              work_ptr, work_cap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 emit_cpcp_sub_cert(ProbView const & pv, u32 sub_step_opc,
                       const u8 *aux_src, u64 aux_len,
                       u8 *out_ptr, u64 out_cap) {
  u32 opc = sub_step_opc & 0xFFFFu;
  if (opc != STEP_OP_SUB_BVP && opc != STEP_OP_SUB_ART) { return 0ULL; }
  u64 bvp_plen = 0ULL;
  u64 bvp_clen = 0ULL;
  const u8 *payload_ptr = aux_src;
  u64 payload_len = aux_len;
  u32 sub_n_arg = 2u;
  if (opc == STEP_OP_SUB_BVP) {
    if (aux_len < 16ULL) { return 0ULL; }
    bvp_plen = read_u64_le(aux_src, 0ULL);
    bvp_clen = read_u64_le(aux_src, 8ULL);
    if (bvp_plen > aux_len - 16ULL || bvp_clen != aux_len - 16ULL - bvp_plen) { return 0ULL; }
    payload_ptr = aux_src + 16ULL;
    payload_len = bvp_plen + bvp_clen;
    sub_n_arg = 4u;
  }
  u32 bool_sid = CPC_NONE_ID;
  for (u32 s = 0u; s < pv.n_sorts; s = s + 1u) {
    if (pv.sort_kind(s) == SORT_BOOL) { bool_sid = s; break; }
  }
  u32 n_sorts_x = 0u;
  if (bool_sid == CPC_NONE_ID) {
    bool_sid = pv.n_sorts;
    n_sorts_x = 1u;
  }
  u32 false_tid = CPC_NONE_ID;
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    if (pv.node_op(i) == NOP_BOOL_FALSE && pv.node_ar(i) == AR_INLINE0 &&
        pv.node_a0(i) == 0u && pv.node_a1(i) == 0u && pv.node_sort(i) == bool_sid) {
      false_tid = i;
      break;
    }
  }
  u32 n_nodes_x = 0u;
  if (false_tid == CPC_NONE_ID) {
    false_tid = pv.n_nodes;
    n_nodes_x = 1u;
  }
  u32 na = pv.n_asserts;
  u32 extra_and_steps = 0u;
  if (opc == STEP_OP_SUB_BVP) {
    for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
      if (pv.node_op(i) == NOP_AND) { extra_and_steps = extra_and_steps + pv.child_count(i); }
    }
  }
  // Exact pre-pass to count projected CNF_AND_POS steps reachable from top-level AND assertions.
  u32 n_proj = 0u;
  if (opc == STEP_OP_SUB_BVP && extra_and_steps > 0u) {
    for (u32 k = 0u; k < na; k = k + 1u) {
      u32 ak = pv.get_assert(k);
      if (pv.node_op(ak) == NOP_AND) { n_proj = n_proj + pv.child_count(ak); }
    }
  }
  u32 n_prior = na + n_proj;
  u32 n_steps = n_prior + 1u;
  u32 step_words = na * 5u + n_proj * 6u + (4u + n_prior + sub_n_arg);
  u64 aux_aligned = align8_u64(payload_len);
  if (aux_aligned > 0x7FFFFFFFULL) { return 0ULL; }
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off);
  u64 step_off   = align8_u64(lit_x_off);
  u64 aux_off    = align8_u64(step_off + static_cast<u64>(step_words) * 4ULL);
  u64 total      = align8_u64(aux_off + aux_aligned);
  if (out_ptr == nullptr || total > out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  write_u32_le(out_ptr, 0ULL, CPC_CERT_MAGIC);
  write_u32_le(out_ptr, 4ULL, CPC_WIRE_VERSION);
  write_u32_le(out_ptr, 8ULL, n_sorts_x);
  write_u32_le(out_ptr, 12ULL, 0u);
  write_u32_le(out_ptr, 16ULL, n_nodes_x);
  write_u32_le(out_ptr, 20ULL, 0u);
  write_u32_le(out_ptr, 24ULL, 0u);
  write_u32_le(out_ptr, 28ULL, n_steps);
  write_u32_le(out_ptr, 32ULL, step_words);
  write_u32_le(out_ptr, 36ULL, 0u);
  write_u32_le(out_ptr, 40ULL, 65536u);
  write_u32_le(out_ptr, 44ULL, static_cast<u32>(aux_aligned));
  if (n_sorts_x == 1u) {
    write_u32_le(out_ptr, sort_x_off + 0ULL, bool_sid);
    write_u32_le(out_ptr, sort_x_off + 4ULL, SORT_BOOL);
    write_u32_le(out_ptr, sort_x_off + 8ULL, 0u);
    write_u32_le(out_ptr, sort_x_off + 12ULL, 0u);
  }
  if (n_nodes_x == 1u) {
    write_u32_le(out_ptr, node_x_off + 0ULL, 0u);
    write_u32_le(out_ptr, node_x_off + 4ULL, 0u);
    write_u32_le(out_ptr, node_x_off + 8ULL, NOP_BOOL_FALSE | (AR_INLINE0 << 16));
    write_u32_le(out_ptr, node_x_off + 12ULL, bool_sid);
  }
  u64 spos = step_off;
  for (u32 k = 0u; k < na; k = k + 1u) {
    write_u32_le(out_ptr, spos + 0ULL, STEP_OP_ASSUME);
    write_u32_le(out_ptr, spos + 4ULL, pv.get_assert(k));
    write_u32_le(out_ptr, spos + 8ULL, 0u);
    write_u32_le(out_ptr, spos + 12ULL, 1u);
    write_u32_le(out_ptr, spos + 16ULL, k);
    spos = spos + 20ULL;
  }
  if (n_proj > 0u) {
    for (u32 k = 0u; k < na; k = k + 1u) {
      u32 ak = pv.get_assert(k);
      if (pv.node_op(ak) == NOP_AND) {
        u32 nc = pv.child_count(ak);
        for (u32 j = 0u; j < nc; j = j + 1u) {
          write_u32_le(out_ptr, spos + 0ULL, STEP_OP_CNF_AND_POS);
          write_u32_le(out_ptr, spos + 4ULL, pv.child_at(ak, j));
          write_u32_le(out_ptr, spos + 8ULL, 0u);
          write_u32_le(out_ptr, spos + 12ULL, 2u);
          write_u32_le(out_ptr, spos + 16ULL, ak);
          write_u32_le(out_ptr, spos + 20ULL, j);
          spos = spos + 24ULL;
        }
      }
    }
  }
  write_u32_le(out_ptr, spos + 0ULL, opc);
  write_u32_le(out_ptr, spos + 4ULL, false_tid);
  write_u32_le(out_ptr, spos + 8ULL, n_prior);
  write_u32_le(out_ptr, spos + 12ULL, sub_n_arg);
  spos = spos + 16ULL;
  for (u32 k = 0u; k < n_prior; k = k + 1u) {
    write_u32_le(out_ptr, spos, k);
    spos = spos + 4ULL;
  }
  if (opc == STEP_OP_SUB_BVP) {
    write_u32_le(out_ptr, spos + 0ULL, 0u);
    write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(bvp_plen));
    write_u32_le(out_ptr, spos + 8ULL, static_cast<u32>(bvp_plen));
    write_u32_le(out_ptr, spos + 12ULL, static_cast<u32>(bvp_clen));
  } else {
    write_u32_le(out_ptr, spos + 0ULL, 0u);
    write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(payload_len));
  }
  for (u64 b = 0ULL; b < payload_len; b = b + 1ULL) {
    out_ptr[aux_off + b] = payload_ptr[b];
  }
  for (u64 b = payload_len; b < aux_aligned; b = b + 1ULL) {
    out_ptr[aux_off + b] = 0u;
  }
  return total;
}

static inline bool bytes_eq(const u8 *a, const u8 *b, u64 len) {
  for (u64 i = 0ULL; i < len; i = i + 1ULL) {
    if (a[i] != b[i]) { return false; }
  }
  return true;
}

static inline bool zero_pad_ok(const u8 *buf, u64 start, u64 end) {
  for (u64 i = start; i < end; i = i + 1ULL) {
    if (buf[i] != 0u) { return false; }
  }
  return true;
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

u64 kb_build_cited_prob(ProbView const & pv, const u32 *cited_asserts,
                        u32 n_cited, u8 *dst, u64 dst_cap) {
  u64 prefix_len = pv.assert_off;
  u64 new_lemma_off = align8_u64(prefix_len + static_cast<u64>(n_cited) * 4ULL);
  u64 new_dt_off = align8_u64(new_lemma_off + static_cast<u64>(pv.n_lemmas) * 4ULL);
  u64 new_total = align8_u64(new_dt_off + static_cast<u64>(pv.n_dt) * 4ULL);
  if (new_total > dst_cap || new_total > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 i = 0ULL; i < prefix_len; i = i + 1ULL) { dst[i] = pv.base[i]; }
  for (u64 i = prefix_len; i < new_total; i = i + 1ULL) { dst[i] = 0u; }
  write_u32_le(dst, 28ULL, n_cited);
  write_u32_le(dst, 40ULL, static_cast<u32>(new_total));
  write_u32_le(dst, 44ULL, 0u);
  for (u32 k = 0u; k < n_cited; k = k + 1u) {
    write_u32_le(dst, prefix_len + static_cast<u64>(k) * 4ULL, cited_asserts[k]);
  }
  u64 old_lemma_off = align8_u64(pv.assert_off + static_cast<u64>(pv.n_asserts) * 4ULL);
  u64 old_dt_off = align8_u64(old_lemma_off + static_cast<u64>(pv.n_lemmas) * 4ULL);
  for (u32 k = 0u; k < pv.n_lemmas; k = k + 1u) {
    u32 lv = read_u32_le(pv.base, old_lemma_off + static_cast<u64>(k) * 4ULL);
    write_u32_le(dst, new_lemma_off + static_cast<u64>(k) * 4ULL, lv);
  }
  for (u32 k = 0u; k < pv.n_dt; k = k + 1u) {
    u32 dv = read_u32_le(pv.base, old_dt_off + static_cast<u64>(k) * 4ULL);
    write_u32_le(dst, new_dt_off + static_cast<u64>(k) * 4ULL, dv);
  }
  return new_total;
}

static inline u32 lookup_lit_map(const u8 *lm_ptr, u32 n_lits, u32 var_id) {
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    if (read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL) == var_id) {
      return read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL + 4ULL);
    }
  }
  return CPC_NONE_ID;
}

static inline bool dimacs_lit_matches_term(ProbView const & pv, const u8 *cert_ptr,
                                           u64 node_x_off, u32 n_nodes_x,
                                           const u8 *lm_ptr, u32 n_lits,
                                           i32 lit, u32 term_tid) {
  u32 v = abs_lit32(lit);
  u32 mapped = lookup_lit_map(lm_ptr, n_lits, v);
  if (mapped == CPC_NONE_ID) { return false; }
  if (lit > 0) { return mapped == term_tid; }
  u32 op = combined_node_op(pv, cert_ptr, node_x_off, term_tid);
  u32 ar = combined_node_ar(pv, cert_ptr, node_x_off, term_tid);
  u32 a0 = combined_node_a0(pv, cert_ptr, node_x_off, term_tid);
  (void)n_nodes_x;
  return (op == NOP_NOT && ar == AR_INLINE1 && a0 == mapped);
}

bool kb_validate_cert_ext(ProbView const & pv, const u8 *cert_ptr, u64 cert_len) {
  if (read_u32_le(cert_ptr, 0ULL) != CPC_CERT_MAGIC ||
      read_u32_le(cert_ptr, 4ULL) != CPC_WIRE_VERSION) {
    return false;
  }
  if ((read_u32_le(cert_ptr, 40ULL) & 7u) != 0u) { return false; }
  if (read_u32_le(cert_ptr, 48ULL) != 0u || read_u32_le(cert_ptr, 52ULL) != 0u ||
      read_u32_le(cert_ptr, 56ULL) != 0u || read_u32_le(cert_ptr, 60ULL) != 0u) {
    return false;
  }
  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 n_steps    = read_u32_le(cert_ptr, 28ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  if (n_sorts_x > 0x1000000u || n_syms_x > 0x1000000u || n_nodes_x > 0x1000000u ||
      n_pool_x > 0x4000000u || n_lit_x > 0x4000000u || n_steps == 0u ||
      n_steps > 0x1000000u || step_words > 0x4000000u) {
    return false;
  }
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 pool_x_raw_end = pool_x_off + static_cast<u64>(n_pool_x) * 4ULL;
  u64 lit_x_off  = align8_u64(pool_x_raw_end);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 step_end   = step_off + static_cast<u64>(step_words) * 4ULL;
  u64 aux_off    = align8_u64(step_end);
  u64 aux_raw_end = aux_off + static_cast<u64>(aux_bytes);
  u64 total      = align8_u64(aux_raw_end);
  if (total > cert_len) { return false; }
  if (!zero_pad_ok(cert_ptr, pool_x_raw_end, lit_x_off) ||
      !zero_pad_ok(cert_ptr, step_end, aux_off) ||
      !zero_pad_ok(cert_ptr, aux_raw_end, total)) {
    return false;
  }
  u32 tot_sorts = pv.n_sorts + n_sorts_x;
  u32 tot_syms  = pv.n_syms + n_syms_x;
  for (u32 s = 0u; s < n_sorts_x; s = s + 1u) {
    u64 soff = sort_x_off + static_cast<u64>(s) * 16ULL;
    u32 gsid = pv.n_sorts + s;
    u32 sk = read_u32_le(cert_ptr, soff + 4ULL);
    u32 sa = read_u32_le(cert_ptr, soff + 8ULL);
    u32 sb = read_u32_le(cert_ptr, soff + 12ULL);
    if (read_u32_le(cert_ptr, soff) != gsid || sk > 9u) { return false; }
    if (sk == SORT_BV && (sa == 0u || sa > MAX_BV_WIDTH || sb != 0u)) { return false; }
    if (sk == 4u && (sa >= gsid || sb >= gsid)) { return false; }
    if (sk == 6u && (sa >= gsid || sb != 0u)) { return false; }
  }
  for (u32 y = 0u; y < n_syms_x; y = y + 1u) {
    u64 yoff = sym_x_off + static_cast<u64>(y) * 16ULL;
    u32 ka = read_u32_le(cert_ptr, yoff + 4ULL);
    u32 rsid = read_u32_le(cert_ptr, yoff + 8ULL);
    u32 poff = read_u32_le(cert_ptr, yoff + 12ULL);
    u32 arity = ka & 0xFFFFFFu;
    if (read_u32_le(cert_ptr, yoff) != pv.n_syms + y || (ka >> 24) > 3u ||
        rsid >= tot_sorts || static_cast<u64>(poff) + static_cast<u64>(arity) > n_pool_x) {
      return false;
    }
    for (u32 j = 0u; j < arity; j = j + 1u) {
      if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(poff + j) * 4ULL) >= tot_sorts) {
        return false;
      }
    }
  }
  for (u32 i = 0u; i < n_nodes_x; i = i + 1u) {
    u64 noff = node_x_off + static_cast<u64>(i) * 16ULL;
    u32 gid = pv.n_nodes + i;
    u32 a0 = read_u32_le(cert_ptr, noff + 0ULL);
    u32 a1 = read_u32_le(cert_ptr, noff + 4ULL);
    u32 op_ar = read_u32_le(cert_ptr, noff + 8ULL);
    u32 op = op_ar & 0xFFFFu;
    u32 ar = op_ar >> 16;
    u32 sid = read_u32_le(cert_ptr, noff + 12ULL);
    if (sid >= tot_sorts || ar > AR_SYMAPP) { return false; }
    if (ar == AR_INLINE0 && (a0 != 0u || a1 != 0u)) { return false; }
    if (ar == AR_INLINE1 && a0 >= gid) { return false; }
    if (ar == AR_INLINE2 && (a0 >= gid || a1 >= gid)) { return false; }
    if (ar == AR_LITERAL && static_cast<u64>(a0) + static_cast<u64>(a1) > n_lit_x) {
      return false;
    }
    if (op == NOP_BV_LIT) {
      if (ar != AR_LITERAL ||
          combined_sort_kind(pv, cert_ptr, sort_x_off, n_sorts_x, sid) != SORT_BV) {
        return false;
      }
      u32 bw = (sid < pv.n_sorts)
                   ? pv.sort_a(sid)
                   : read_u32_le(cert_ptr,
                                 sort_x_off + static_cast<u64>(sid - pv.n_sorts) * 16ULL + 8ULL);
      u32 want = static_cast<u32>((static_cast<u64>(bw) + 63ULL) >> 6);
      if (a1 != want) { return false; }
      u32 rem = bw & 63u;
      if (rem != 0u) {
        u64 top = read_u64_le(cert_ptr, lit_x_off + static_cast<u64>(a0 + a1 - 1u) * 8ULL);
        if ((top >> rem) != 0ULL) { return false; }
      }
    }
    if (ar == AR_SYMREF && (a0 >= tot_syms || a1 != 0u)) { return false; }
    if (ar == AR_POOLED) {
      if (static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool_x) { return false; }
      for (u32 k = 0u; k < a1; k = k + 1u) {
        if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + k) * 4ULL) >= gid) {
          return false;
        }
      }
    }
    if (ar == AR_SYMAPP) {
      if (a1 < 1u || static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool_x) { return false; }
      if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0) * 4ULL) >= tot_syms) {
        return false;
      }
      for (u32 k = 1u; k < a1; k = k + 1u) {
        if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + k) * 4ULL) >= gid) {
          return false;
        }
      }
    }
  }
  return true;
}

u64 kb_check_lrat_step(ProbView const & pv, const u8 *cert_ptr, u64 arg_off_and_nprem,
                       const u32 *cited_asserts, u8 *work_ptr, u64 work_cap) {
  u64 final_arg_off = arg_off_and_nprem >> 32;
  u32 n_prem        = static_cast<u32>(arg_off_and_nprem & 0xFFFFFFFFULL);
  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off + static_cast<u64>(n_pool_x) * 4ULL);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 aux_off    = align8_u64(step_off + static_cast<u64>(step_words) * 4ULL);
  u32 tot_nodes  = pv.n_nodes + n_nodes_x;

  u64 lm_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
  u32 n_lits = read_u32_le(cert_ptr, final_arg_off + 4ULL);
  u64 dm_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 8ULL));
  u64 dm_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 12ULL));
  u64 lr_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 16ULL));
  u64 lr_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 20ULL));
  u64 lm_bytes = static_cast<u64>(n_lits) * 8ULL;
  if (lm_off + lm_bytes > static_cast<u64>(aux_bytes) ||
      dm_off + dm_len > static_cast<u64>(aux_bytes) ||
      lr_off + lr_len > static_cast<u64>(aux_bytes)) {
    return 0ULL;
  }
  const u8 *lm_ptr = cert_ptr + aux_off + lm_off;
  const u8 *dm_ptr = cert_ptr + aux_off + dm_off;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    u32 vid = read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL);
    u32 tid = read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL + 4ULL);
    if (vid == 0u || tid >= tot_nodes) { return 0ULL; }
    u32 sid = combined_node_sid(pv, cert_ptr, node_x_off, tid);
    if (combined_sort_kind(pv, cert_ptr, sort_x_off, n_sorts_x, sid) != SORT_BOOL) {
      return 0ULL;
    }
    for (u32 j = 0u; j < i; j = j + 1u) {
      if (read_u32_le(lm_ptr, static_cast<u64>(j) * 8ULL) == vid) { return 0ULL; }
    }
  }
  if (work_cap < static_cast<u64>(sizeof(LratCapCtx)) + 2048ULL) { return 0ULL; }
  LratCapCtx *g = reinterpret_cast<LratCapCtx *>(work_ptr);
  u64 off = align8_u64(static_cast<u64>(sizeof(LratCapCtx)));
  u32 max_c = 16384u;
  u64 c_u32_b = align8_u64(static_cast<u64>(max_c) * 4ULL);
  if (work_cap <= off + 2ULL * c_u32_b + 1024ULL) { return 0ULL; }
  g->cl_off = reinterpret_cast<u32 *>(work_ptr + off); off = off + c_u32_b;
  g->cl_len = reinterpret_cast<u32 *>(work_ptr + off); off = off + c_u32_b;
  g->lit_pool = reinterpret_cast<i32 *>(work_ptr + off);
  g->pool_cap = static_cast<u32>((work_cap - off) >> 2);
  g->max_clauses = max_c;
  if (!parse_dimacs_for_lrat(*g, dm_ptr, dm_len)) { return 0ULL; }
  if (skip_dimacs_ws(dm_ptr, g->parse_pos, dm_len) != dm_len) { return 0ULL; }
  for (u32 cid = 1u; cid <= g->nc; cid = cid + 1u) {
    u32 coff = g->cl_off[cid];
    u32 clen = g->cl_len[cid];
    bool ok_cl = false;
    for (u32 p = 0u; p < n_prem; p = p + 1u) {
      u32 ptid = cited_asserts[p];
      if (clen == 1u &&
          dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                  lm_ptr, n_lits, g->lit_pool[coff], ptid)) {
        ok_cl = true;
        break;
      }
      u32 op = combined_node_op(pv, cert_ptr, node_x_off, ptid);
      u32 ar = combined_node_ar(pv, cert_ptr, node_x_off, ptid);
      u32 a0 = combined_node_a0(pv, cert_ptr, node_x_off, ptid);
      u32 a1 = combined_node_a1(pv, cert_ptr, node_x_off, ptid);
      bool is_c = (ptid >= pv.n_nodes);
      if (op == NOP_OR && ar == AR_INLINE2 && clen == 2u) {
        if (dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                    lm_ptr, n_lits, g->lit_pool[coff], a0) &&
            dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                    lm_ptr, n_lits, g->lit_pool[coff + 1u], a1)) {
          ok_cl = true;
          break;
        }
      } else if (op == NOP_OR && ar == AR_POOLED && clen == a1) {
        bool all_m = true;
        for (u32 j = 0u; j < clen; j = j + 1u) {
          u32 c_tid = is_c
            ? ((a0 + j < n_pool_x)
                ? read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + j) * 4ULL)
                : CPC_NONE_ID)
            : pv.get_pool(a0 + j);
          if (c_tid == CPC_NONE_ID ||
              !dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                       lm_ptr, n_lits, g->lit_pool[coff + j], c_tid)) {
            all_m = false;
            break;
          }
        }
        if (all_m) { ok_cl = true; break; }
      }
    }
    if (!ok_cl) { return 0ULL; }
  }
  u64 rc = lrat_check_bytes(dm_ptr, dm_len, cert_ptr + aux_off + lr_off, lr_len,
                            work_ptr, work_cap);
  return (rc == 1ULL) ? 1ULL : 0ULL;
}

extern \"C\" u64 sundance_bv_check_cpcp_cert(const u8 *prob_ptr, u64 prob_len,
                                             const u8 *cert_ptr, u64 cert_len,
                                             u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || cert_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  if (cert_len < 64ULL || work_cap < 4096ULL) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap < pad + pv_sz + 2048ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  if (!kb_validate_cert_ext(*pv, cert_ptr, cert_len)) { return 0ULL; }

  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 n_steps    = read_u32_le(cert_ptr, 28ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off + static_cast<u64>(n_pool_x) * 4ULL);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 step_end   = step_off + static_cast<u64>(step_words) * 4ULL;
  u64 aux_off    = align8_u64(step_end);
  u32 tot_nodes  = pv->n_nodes + n_nodes_x;

  // Carve fact_concl[n_steps] in scratch after ProbView.
  u64 facts_bytes = align8_u64(static_cast<u64>(n_steps) * 4ULL);
  if (avail <= pv_sz + facts_bytes + 1024ULL) { return 0ULL; }
  u32 *fact_concl = reinterpret_cast<u32 *>(wbase + pv_sz);

  u64 spos = step_off;
  u32 final_opc = 0u;
  u32 final_concl = CPC_NONE_ID;
  u32 final_n_prem = 0u;
  u32 final_n_arg = 0u;
  u64 final_prem_off = 0ULL;
  u64 final_arg_off = 0ULL;
  for (u32 s = 0u; s < n_steps; s = s + 1u) {
    if (spos + 16ULL > step_end) { return 0ULL; }
    u32 opc_fl = read_u32_le(cert_ptr, spos + 0ULL);
    u32 concl  = read_u32_le(cert_ptr, spos + 4ULL);
    u32 n_prem = read_u32_le(cert_ptr, spos + 8ULL);
    u32 n_arg  = read_u32_le(cert_ptr, spos + 12ULL);
    if ((opc_fl >> 16) != 0u || (opc_fl & 0xFFFFu) == 0u) { return 0ULL; }
    u64 body_b = (static_cast<u64>(n_prem) + static_cast<u64>(n_arg)) * 4ULL;
    if (body_b > step_end - (spos + 16ULL)) { return 0ULL; }
    u32 opc = opc_fl & 0xFFFFu;
    if (s + 1u < n_steps) {
      if (opc == STEP_OP_ASSUME) {
        if (n_prem != 0u || n_arg != 1u) { return 0ULL; }
        u32 slot = read_u32_le(cert_ptr, spos + 16ULL);
        if (slot >= pv->n_asserts || pv->get_assert(slot) != concl) { return 0ULL; }
        fact_concl[s] = concl;
      } else if (opc == STEP_OP_CNF_AND_POS && n_prem == 0u && n_arg == 2u) {
        u32 atid = read_u32_le(cert_ptr, spos + 16ULL);
        u32 cidx = read_u32_le(cert_ptr, spos + 20ULL);
        bool prov = false;
        for (u32 k = 0u; k < s; k = k + 1u) {
          if (fact_concl[k] == atid) { prov = true; break; }
        }
        if (!prov || atid >= pv->n_nodes || pv->node_op(atid) != NOP_AND ||
            cidx >= pv->child_count(atid) || pv->child_at(atid, cidx) != concl) {
          return 0ULL;
        }
        fact_concl[s] = concl;
      } else {
        return 0ULL;
      }
    } else {
      for (u32 p = 0u; p < n_prem; p = p + 1u) {
        if (read_u32_le(cert_ptr, spos + 16ULL + static_cast<u64>(p) * 4ULL) >= s) {
          return 0ULL;
        }
      }
      final_opc = opc;
      final_concl = concl;
      final_n_prem = n_prem;
      final_n_arg = n_arg;
      final_prem_off = spos + 16ULL;
      final_arg_off = spos + 16ULL + static_cast<u64>(n_prem) * 4ULL;
    }
    spos = spos + 16ULL + body_b;
  }
  if (spos != step_end || final_concl >= tot_nodes || final_arg_off > 0xFFFFFFFFULL) {
    return 0ULL;
  }
  {
    u32 cop  = combined_node_op(*pv, cert_ptr, node_x_off, final_concl);
    u32 car  = combined_node_ar(*pv, cert_ptr, node_x_off, final_concl);
    u32 ca0  = combined_node_a0(*pv, cert_ptr, node_x_off, final_concl);
    u32 ca1  = combined_node_a1(*pv, cert_ptr, node_x_off, final_concl);
    u32 csid = combined_node_sid(*pv, cert_ptr, node_x_off, final_concl);
    if (cop != NOP_BOOL_FALSE || car != AR_INLINE0 || ca0 != 0u || ca1 != 0u ||
        combined_sort_kind(*pv, cert_ptr, sort_x_off, n_sorts_x, csid) != SORT_BOOL) {
      return 0ULL;
    }
  }

  // Materialize cited_asserts[0 ..< final_n_prem] after fact_concl.
  u64 cur_off = pv_sz + facts_bytes;
  u64 cited_bytes = align8_u64(static_cast<u64>(final_n_prem + 1u) * 4ULL);
  if (avail <= cur_off + cited_bytes + 1024ULL) { return 0ULL; }
  u32 *cited_asserts = reinterpret_cast<u32 *>(wbase + cur_off);
  cur_off = cur_off + cited_bytes;
  for (u32 p = 0u; p < final_n_prem; p = p + 1u) {
    u32 pid = read_u32_le(cert_ptr, final_prem_off + static_cast<u64>(p) * 4ULL);
    cited_asserts[p] = fact_concl[pid];
  }

  if (final_opc == STEP_OP_SUB_LRAT) {
    if (final_n_arg != 6u) { return 0ULL; }
    u64 pk = (final_arg_off << 32) | static_cast<u64>(final_n_prem);
    return kb_check_lrat_step(*pv, cert_ptr, pk, cited_asserts, wbase + cur_off, avail - cur_off);
  }

  // Reconstruct cited_prob from the cited premise assertions and tie CERT.AUX directly to it!
  u64 cprob_need = align8_u64(pv->total_bytes + static_cast<u64>(final_n_prem) * 4ULL + 16ULL);
  if (avail <= cur_off + cprob_need + 2048ULL) { return 0ULL; }
  u8 *cprob_buf = wbase + cur_off;
  u64 cprob_len = kb_build_cited_prob(*pv, cited_asserts, final_n_prem, cprob_buf, cprob_need);
  if (cprob_len == 0ULL) { return 0ULL; }
  cur_off = cur_off + cprob_need;

  u64 rem = avail - cur_off;
  u64 regen_cap = align8_u64(rem >> 2);
  if (regen_cap < 512ULL || rem <= regen_cap + 1024ULL) { return 0ULL; }
  u8 *regen_buf = wbase + cur_off;
  u8 *sub_work = regen_buf + regen_cap;
  u64 sub_wcap = rem - regen_cap;

  if (final_opc == STEP_OP_SUB_ART) {
    if (final_n_arg != 2u) { return 0ULL; }
    u64 prog_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
    u64 prog_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 4ULL));
    if (prog_off + prog_len > static_cast<u64>(aux_bytes)) { return 0ULL; }
    if (prog_len > regen_cap) { return 0ULL; }
    u64 rlen = sundance_bv_lower_prob(cprob_buf, cprob_len, regen_buf, regen_cap,
                                      sub_work, sub_wcap);
    if (rlen == 0ULL || rlen != prog_len ||
        !bytes_eq(regen_buf, cert_ptr + aux_off + prog_off, prog_len)) {
      return 0ULL;
    }
    u64 rc = bv_solve_bytes(cert_ptr + aux_off + prog_off, prog_len,
                            sub_work, sub_wcap, DEFAULT_SOLVE_FUEL);
    return (rc == 20ULL) ? 1ULL : 0ULL;
  }

  if (final_opc == STEP_OP_SUB_BVP) {
    if (final_n_arg != 4u) { return 0ULL; }
    u64 p_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
    u64 p_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 4ULL));
    u64 c_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 8ULL));
    u64 c_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 12ULL));
    if (p_off + p_len > static_cast<u64>(aux_bytes) ||
        c_off + c_len > static_cast<u64>(aux_bytes)) {
      return 0ULL;
    }
    u64 elen = sundance_bvpoly_try_emit(cprob_buf, cprob_len, regen_buf, regen_cap,
                                        sub_work, sub_wcap);
    if (elen < 16ULL || read_u64_le(regen_buf, 0ULL) != p_len ||
        16ULL + p_len > elen ||
        !bytes_eq(regen_buf + 16ULL, cert_ptr + aux_off + p_off, p_len)) {
      return 0ULL;
    }
    u64 rc = bvpoly_check_bytes(cert_ptr + aux_off + p_off, p_len,
                                cert_ptr + aux_off + c_off, c_len,
                                sub_work, sub_wcap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }

  return 0ULL;
}

u64 extract_bv_model_from_work(const u8 *bvp32_ptr, const u8 *work_base,
                               u8 *out_ptr, u64 out_cap) {
  u32 n_vars = read_u32_le(bvp32_ptr, 8ULL);
  bool is_triv = (read_u64_le(work_base, 0ULL) == BV_TRIVIAL_SAT_SENTINEL);
  u64 mv = 0ULL;
  const i8 *vals = nullptr;
  if (!is_triv) {
    const u8 *kh = work_base + KISSAT_M6_EXT_BYTES;
    mv = read_u64_le(kh, 0ULL);
    vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
  }
  u64 total = 16ULL;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 vw = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
    u32 n_limbs = (vw + 63u) >> 6;
    total = total + 16ULL + static_cast<u64>(n_limbs) * 8ULL;
  }
  if (out_ptr == nullptr || total > out_cap || total > 0xFFFFFFFFULL) { return 0ULL; }
  write_u32_le(out_ptr, 0ULL, BVMD_MODEL_MAGIC);
  write_u32_le(out_ptr, 4ULL, 1u);
  write_u32_le(out_ptr, 8ULL, n_vars);
  write_u32_le(out_ptr, 12ULL, static_cast<u32>(total));
  u64 pos = 16ULL;
  u32 cur_atom = 1u;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 sym_id = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL);
    u32 vw     = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
    u32 n_limbs = (vw + 63u) >> 6;
    write_u32_le(out_ptr, pos + 0ULL, sym_id);
    write_u32_le(out_ptr, pos + 4ULL, vw);
    write_u32_le(out_ptr, pos + 8ULL, n_limbs);
    write_u32_le(out_ptr, pos + 12ULL, 0u);
    pos = pos + 16ULL;
    for (u32 l = 0u; l < n_limbs; l = l + 1u) {
      u64 limb = 0ULL;
      u32 b_base = l << 6;
      for (u32 b = 0u; b < 64u && (b_base + b) < vw; b = b + 1u) {
        u64 atom = static_cast<u64>(cur_atom + b_base + b);
        if (!is_triv && vals != nullptr && atom < mv &&
            vals[atom << 1] > static_cast<i8>(0)) {
          limb = limb | (1ULL << b);
        }
      }
      write_u64_le(out_ptr, pos, limb);
      pos = pos + 8ULL;
    }
    cur_atom = cur_atom + vw;
  }
  return total;
}

extern \"C\" u64 sundance_bv_solve_via_bitblast(const u8 *bvp32_ptr, u64 bvp32_len,
                                                u8 *model_out, u64 model_cap,
                                                u8 *work_ptr, u64 work_cap) {
  if (bvp32_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 256ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 rc = bv_solve_bytes(bvp32_ptr, bvp32_len, wbase, avail, DEFAULT_SOLVE_FUEL);
  if (rc == 10ULL && model_out != nullptr && model_cap > 0ULL) {
    if (extract_bv_model_from_work(bvp32_ptr, wbase, model_out, model_cap) == 0ULL) {
      return 0ULL;
    }
  }
  return rc;
}

extern \"C\" u64 sundance_bv_solve_prob_fueled(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                               u8 *out_ptr, u64 out_cap,
                                               u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 prob_len = prob_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(prob_len_and_fuel >> 32);
  u64 eff_fuel = (f32 == 0u) ? DEFAULT_SOLVE_FUEL : static_cast<u64>(f32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap <= pad + pv_sz + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  u8 *dyn = wbase + pv_sz;
  u64 avail = work_cap - pad - pv_sz;
  if (avail < static_cast<u64>(pv->n_nodes) + 1024ULL) { return 0ULL; }
  u32 route_cls = kb_classify_bv_prob(*pv, dyn);
  if (route_cls == 0u) { return 0ULL; }
  u64 aux_cap = align8_u64(avail >> 2);
  if (aux_cap < 1024ULL || avail <= aux_cap + 4096ULL) { return 0ULL; }
  u8 *aux_buf = dyn;
  u8 *sub_work = dyn + aux_cap;
  u64 sub_wcap = avail - aux_cap;
  if (route_cls == 1u) {
    u64 bvp64_len = sundance_bvpoly_try_emit(prob_ptr, prob_len, aux_buf, aux_cap,
                                             sub_work, sub_wcap);
    if (bvp64_len > 0ULL &&
        sundance_bv_verify_step(STEP_OP_SUB_BVP, aux_buf, bvp64_len,
                                sub_work, sub_wcap, eff_fuel) == 1ULL) {
      u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_BVP, aux_buf, bvp64_len, out_ptr, out_cap);
      if (clen > 0ULL && sub_wcap >= 128ULL) {
        u32 *vm17 = reinterpret_cast<u32 *>(sub_work);
        u32 width = static_cast<u32>(read_u64_le(aux_buf, 24ULL));
        u32 nv = kb_extract_bvp64_vmap(*pv, width, sub_work + 72ULL, sub_wcap - 72ULL, vm17);
        u64 vm_bytes = align8_u64(static_cast<u64>(1u + nv) * 4ULL);
        if (nv <= 16u && clen + vm_bytes <= out_cap) {
          for (u64 z = 0ULL; z < vm_bytes; z = z + 1ULL) { out_ptr[clen + z] = 0u; }
          for (u32 j = 0u; j <= nv; j = j + 1u) {
            write_u32_le(out_ptr, clen + static_cast<u64>(j) * 4ULL, vm17[j]);
          }
          u32 old_aux = read_u32_le(out_ptr, 44ULL);
          write_u32_le(out_ptr, 44ULL, old_aux + static_cast<u32>(vm_bytes));
          return 20ULL;
        }
      }
      if (clen > 0ULL) { return 20ULL; }
    }
  }
  u64 bvp32_len = sundance_bv_lower_prob(prob_ptr, prob_len, aux_buf, aux_cap,
                                         sub_work, sub_wcap);
  if (bvp32_len == 0ULL) { return 0ULL; }
  u64 rc = bv_solve_bytes(aux_buf, bvp32_len, sub_work, sub_wcap, eff_fuel);
  if (rc == 20ULL) {
    u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_ART, aux_buf, bvp32_len, out_ptr, out_cap);
    return (clen > 0ULL) ? 20ULL : 0ULL;
  }
  if (rc == 10ULL) {
    u64 mlen = extract_bv_model_from_work(aux_buf, sub_work, out_ptr, out_cap);
    return (mlen > 0ULL) ? 10ULL : 0ULL;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_bv_solve_prob(const u8 *prob_ptr, u64 prob_len,
                                        u8 *out_ptr, u64 out_cap,
                                        u8 *work_ptr, u64 work_cap) {
  if (prob_len > 0xFFFFFFFFULL) { return 0ULL; }
  return sundance_bv_solve_prob_fueled(prob_ptr, prob_len, out_ptr, out_cap, work_ptr, work_cap);
}

extern \"C\" u64 sundance_sat_solve_dimacs_fueled(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                                                  u8 *out_ptr, u64 out_cap,
                                                  u8 *work_ptr, u64 work_cap) {
  if (cnf_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 cnf_len = cnf_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(cnf_len_and_fuel >> 32);
  u64 eff_fuel = (f32 == 0u) ? DEFAULT_SOLVE_FUEL : static_cast<u64>(f32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 rc = kissat_solve_bytes(cnf_ptr, cnf_len, wbase, avail, eff_fuel);
  if (rc == 10ULL) {
    const u8 *kh = wbase + KISSAT_M6_EXT_BYTES;
    u64 mv = read_u64_le(kh, 0ULL);
    const i8 *vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
    if (8ULL + mv > out_cap || vals == nullptr) { return 0ULL; }
    write_u32_le(out_ptr, 0ULL, SATM_MODEL_MAGIC);
    write_u32_le(out_ptr, 4ULL, static_cast<u32>(mv));
    for (u64 i = 0ULL; i < mv; i = i + 1ULL) {
      out_ptr[8ULL + i] = (vals[i << 1] > static_cast<i8>(0)) ? 1u : 0u;
    }
    return 10ULL;
  }
  if (rc == 20ULL) {
    if (out_cap <= 16ULL + cnf_len) { return 0ULL; }
    u8 *prf_dst = out_ptr + 16ULL + cnf_len;
    u64 prf_cap = out_cap - 16ULL - cnf_len;
    if (prf_cap > 0xFFFFFFFFULL) { prf_cap = 0xFFFFFFFFULL; }
    u64 pk_cap = prf_cap | (static_cast<u64>(f32) << 32);
    u64 prf_len = capture_binary_lrat_fueled(cnf_ptr, cnf_len, prf_dst, pk_cap, wbase, avail);
    if (prf_len == 0ULL) { return 0ULL; }
    if (lrat_check_bytes(cnf_ptr, cnf_len, prf_dst, prf_len, wbase, avail) != 1ULL) {
      return 0ULL;
    }
    write_u64_le(out_ptr, 0ULL, cnf_len);
    write_u64_le(out_ptr, 8ULL, prf_len);
    for (u64 i = 0ULL; i < cnf_len; i = i + 1ULL) { out_ptr[16ULL + i] = cnf_ptr[i]; }
    return 20ULL;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_sat_solve_dimacs(const u8 *cnf_ptr, u64 cnf_len,
                                           u8 *out_ptr, u64 out_cap,
                                           u8 *work_ptr, u64 work_cap) {
  if (cnf_len > 0xFFFFFFFFULL) { return 0ULL; }
  return sundance_sat_solve_dimacs_fueled(cnf_ptr, cnf_len, out_ptr, out_cap, work_ptr, work_cap);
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
    for (u32 i = 0u; i < ws.n_nodes; i = i + 1u) {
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
  if (ws.oom != 0u || ws.n_step_words + 4u + na > ws.cap_step_words) { ws.oom = 1u; return; }
  u32 p = ws.n_step_words;
  ws.step_words[p] = opc & 0xFFFFu; ws.step_words[p + 1u] = concl;
  ws.step_words[p + 2u] = 0u;       ws.step_words[p + 3u] = na;
  for (u32 i = 0u; i < na; i = i + 1u) { ws.step_words[p + 4u + i] = args[i]; }
  ws.n_step_words = p + 4u + na;
  ws.n_steps = ws.n_steps + 1u;
}

void pc_add_clause(PropCloseWs & ws, const i32 *lits, u32 nl) {
  if (ws.oom != 0u || ws.n_clauses >= ws.cap_clauses || ws.n_cl_lits + nl > ws.cap_cl_lits) {
    ws.oom = 1u; return;
  }
  u32 off = ws.n_cl_lits;
  for (u32 i = 0u; i < nl; i = i + 1u) { ws.cl_lits[off + i] = lits[i]; }
  ws.n_cl_lits = off + nl;
  ws.cl_off[ws.n_clauses] = off; ws.cl_len[ws.n_clauses] = nl;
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

static u64 pc_put_dec(u8 *dst, u64 cap, u64 pos, u32 val) {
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

static void pc_write_scpr_hdr(u8 *out_ptr, u32 verdict_flags, u32 plen,
                              u32 pay_off, u32 pay_len, u32 n_steps) {
  write_u32_le(out_ptr, 0ULL, SCPR_RES_MAGIC);
  write_u32_le(out_ptr, 4ULL, verdict_flags & 0xFFFFu);
  write_u32_le(out_ptr, 8ULL, 32u);            write_u32_le(out_ptr, 12ULL, plen);
  write_u32_le(out_ptr, 16ULL, pay_off);       write_u32_le(out_ptr, 20ULL, pay_len);
  write_u32_le(out_ptr, 24ULL, n_steps);       write_u32_le(out_ptr, 28ULL, verdict_flags >> 16);
}

static u64 pc_write_sym_satm(ProbView const & pv, PropCloseWs const & ws,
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
      if (concl == ws.false_tid) { ws.has_false_fact = 1u; return true; }
      if (cop != NOP_BOOL_TRUE && cop != NOP_AND) {
        ws.tmp_cl[0] = pc_term_to_lit(ws, concl);
        pc_add_clause(ws, ws.tmp_cl, 1u);
      }
    } else if (opc == STEP_OP_AND_ELIM && np == 1u && na == 1u) {
      u32 afact = read_u32_le(in_cert, spos + 16ULL);
      if (afact >= s) { return false; }
      ws.tmp_args[0] = ws.in_fact_tid[afact];
      ws.tmp_args[1] = read_u32_le(in_cert, spos + 20ULL);
      pc_emit_step(ws, STEP_OP_CNF_AND_POS, concl, ws.tmp_args, 2u);
      if (concl == ws.false_tid) { ws.has_false_fact = 1u; return true; }
      if (cop != NOP_BOOL_TRUE) {
        ws.tmp_cl[0] = pc_term_to_lit(ws, concl);
        pc_add_clause(ws, ws.tmp_cl, 1u);
      }
    } else if (opc >= STEP_OP_CNF_AND_POS && opc <= STEP_OP_CNF_ITE_NEG3 && cop == NOP_OR) {
      u32 clen = (car == AR_INLINE2) ? 2u : ((car == AR_POOLED) ? ws.nodes[concl].a1 : 0u);
      if (clen < 2u || clen > 256u) { return false; }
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

  u32 base_nn = pv.n_nodes + nn_x;
  ws.cap_nodes = base_nn * 4u + 64u;
  ws.cap_pool = (pv.n_pool + np_x) * 4u + 128u;
  ws.cap_vars = (ab_in / 8u) * 4u + 64u;
  ws.cap_tid_map = ws.cap_nodes;
  ws.cap_step_words = sw_in * 4u + 256u;
  ws.cap_clauses = ns_in * 3u + 128u;
  ws.cap_cl_lits = ws.cap_clauses * 4u;
  u64 cur = align8_u64(static_cast<u64>(sizeof(ProbView))) +
            align8_u64(static_cast<u64>(sizeof(PropCloseWs)));
  u64 b_nd = align8_u64(static_cast<u64>(ws.cap_nodes) * 16ULL);
  u64 b_pl = align8_u64(static_cast<u64>(ws.cap_pool) * 4ULL);
  u64 b_lm = align8_u64(static_cast<u64>(ws.cap_vars) * 4ULL);
  u64 b_tm = align8_u64(static_cast<u64>(ws.cap_tid_map) * 4ULL);
  u64 b_if = align8_u64(static_cast<u64>(ns_in + 2u) * 4ULL);
  u64 b_sw = align8_u64(static_cast<u64>(ws.cap_step_words) * 4ULL);
  u64 b_co = align8_u64(static_cast<u64>(ws.cap_clauses) * 4ULL);
  u64 b_cl = align8_u64(static_cast<u64>(ws.cap_cl_lits) * 4ULL);
  u64 ws_end = cur + b_nd + b_pl + b_lm + b_tm + b_if + b_sw + 2ULL * b_co + b_cl + 1088ULL;
  if (work_avail <= ws_end + 8192ULL) { return 0ULL; }
  ws.nodes       = reinterpret_cast<NodeRec *>(wbase + cur); cur = cur + b_nd;
  ws.pool        = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_pl;
  ws.lit_map_tid = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_lm;
  ws.tid_to_var  = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_tm;
  ws.in_fact_tid = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_if;
  ws.step_words  = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_sw;
  ws.cl_off      = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_co;
  ws.cl_len      = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + b_co;
  ws.cl_lits     = reinterpret_cast<i32 *>(wbase + cur);     cur = cur + b_cl;
  ws.tmp_cl      = reinterpret_cast<i32 *>(wbase + cur);     cur = cur + 1024ULL;
  ws.tmp_args    = reinterpret_cast<u32 *>(wbase + cur);     cur = cur + 64ULL;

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
  ws.n_nodes = base_nn; ws.n_pool = pv.n_pool + np_x; ws.n_vars = ab_in / 8u;
  ws.n_steps = 0u; ws.n_step_words = 0u; ws.n_clauses = 0u; ws.n_cl_lits = 0u;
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

static u64 pc_emit_sub_lrat_cert(PropCloseWs const & ws, const u8 *dm_buf, u64 dm_len,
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

  u64 dm_cap = align8_u64(sub_wcap >> 3); u64 lr_cap = align8_u64(sub_wcap >> 3);
  if (dm_cap < 256ULL || sub_wcap <= dm_cap + lr_cap + 4096ULL) { return 0ULL; }
  u8 *dm_buf = sub_w; u8 *lr_buf = sub_w + dm_cap;
  u8 *k_work = lr_buf + lr_cap; u64 k_wcap = sub_wcap - dm_cap - lr_cap;
  u64 dm_len = pc_write_dimacs(*ws, dm_buf, dm_cap);
  if (dm_len == 0ULL) { return 0ULL; }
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
  u64 c_tot = pc_emit_sub_lrat_cert(*ws, dm_buf, dm_len, lr_buf,
                                    lr_len | (pay_cap << 32), pay_dst);
  if (c_tot == 0ULL) { return 0ULL; }
  pc_write_scpr_hdr(out_ptr, 20u | (1u << 16), static_cast<u32>(out_plen),
                    static_cast<u32>(pay_off), static_cast<u32>(c_tot), ws->n_steps + 1u);
  return 20ULL;
}

} // namespace sundance::bv
"

/-! ## 3d. End-to-End SMT-LIB2 Prop & BV Entrypoints (`kissat_prop_driver`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_prop_driver "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 sundance_frontend_query_bytes(const u8 *in_ptr, u64 in_len_and_query,
                                    u8 *out_ptr, u64 out_cap,
                                    u8 *heap_ptr, u64 heap_cap);
  u64 sundance_prop_close_frontend(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                   u8 *out_ptr, u64 out_cap,
                                   u8 *work_ptr, u64 work_cap);
  u64 sundance_bv_solve_prob_fueled(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                    u8 *out_ptr, u64 out_cap,
                                    u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {

// `in_len_and_query`: low 32 = in_len, high 32 = 0 (final check-sat) or (query_idx + 1).
// `out_cap_and_fuel`: low 32 = out_cap, high 32 = 0 (DEFAULT_SOLVE_FUEL) or solve_fuel.
extern \"C\" u64 sundance_prop_solve_smt2(const u8 *in_ptr, u64 in_len_and_query,
                                          u8 *out_ptr, u64 out_cap_and_fuel,
                                          u8 *work_ptr, u64 work_cap) {
  if (in_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 out_cap = out_cap_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(out_cap_and_fuel >> 32);
  u64 in_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 q_enc = static_cast<u32>(in_len_and_query >> 32);
  u32 q_arg = (q_enc == 0u) ? CPC_NONE_ID : (q_enc - 1u);
  u64 fe_query = in_len | (static_cast<u64>(q_arg) << 32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 131072ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 fe_cap = align8_u64(avail >> 2);
  if (fe_cap < 16384ULL || avail <= fe_cap + 65536ULL) { return 0ULL; }
  u8 *fe_out = wbase;
  u8 *sub_work = wbase + fe_cap;
  u64 sub_wcap = avail - fe_cap;
  if (sundance_frontend_query_bytes(in_ptr, fe_query, fe_out, fe_cap,
                                    sub_work, sub_wcap) != 1ULL) {
    return 0ULL;
  }
  u64 pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) |
              (static_cast<u64>(fuel32) << 32);
  return sundance_prop_close_frontend(fe_out, pk_fe, out_ptr, out_cap, sub_work, sub_wcap);
}

extern \"C\" u64 sundance_bv_solve_smt2(const u8 *in_ptr, u64 in_len_and_query,
                                        u8 *out_ptr, u64 out_cap_and_fuel,
                                        u8 *work_ptr, u64 work_cap) {
  if (in_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 out_cap = out_cap_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(out_cap_and_fuel >> 32);
  u64 in_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 q_enc = static_cast<u32>(in_len_and_query >> 32);
  u32 q_arg = (q_enc == 0u) ? CPC_NONE_ID : (q_enc - 1u);
  u64 fe_query = in_len | (static_cast<u64>(q_arg) << 32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 131072ULL || out_cap < 128ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 fe_cap = align8_u64(avail >> 2);
  if (fe_cap < 16384ULL || avail <= fe_cap + 65536ULL) { return 0ULL; }
  u8 *fe_out = wbase;
  u8 *sub_work = wbase + fe_cap;
  u64 sub_wcap = avail - fe_cap;
  if (sundance_frontend_query_bytes(in_ptr, fe_query, fe_out, fe_cap,
                                    sub_work, sub_wcap) != 1ULL) {
    return 0ULL;
  }
  if (read_u32_le(fe_out, 0ULL) != 1u || read_u32_le(fe_out, 84ULL) != 0u) { return 0ULL; }
  u64 p_off = static_cast<u64>(read_u32_le(fe_out, 48ULL));
  u64 p_len = static_cast<u64>(read_u32_le(fe_out, 52ULL));
  if (p_len == 0ULL || p_off + p_len > fe_cap || 32ULL + p_len >= out_cap) { return 0ULL; }
  for (u64 i = 0ULL; i < p_len; i = i + 1ULL) { out_ptr[32ULL + i] = fe_out[p_off + i]; }
  u64 pay_off = align8_u64(32ULL + p_len);
  for (u64 z = 32ULL + p_len; z < pay_off && z < out_cap; z = z + 1ULL) { out_ptr[z] = 0u; }
  if (pay_off >= out_cap) { return 0ULL; }
  u64 pk_plen = p_len | (static_cast<u64>(fuel32) << 32);
  u64 rc = sundance_bv_solve_prob_fueled(out_ptr + 32ULL, pk_plen,
                                         out_ptr + pay_off, out_cap - pay_off,
                                         sub_work, sub_wcap);
  if (rc != 10ULL && rc != 20ULL) { return 0ULL; }
  u32 pay_len = 0u;
  u32 n_steps = 0u;
  if (rc == 10ULL) {
    pay_len = read_u32_le(out_ptr + pay_off, 12ULL);
  } else {
    n_steps = read_u32_le(out_ptr + pay_off, 28ULL);
    u32 sw = read_u32_le(out_ptr + pay_off, 32ULL);
    u32 ab = read_u32_le(out_ptr + pay_off, 44ULL);
    u64 c_sz = align8_u64(align8_u64(64ULL + static_cast<u64>(sw) * 4ULL) + static_cast<u64>(ab));
    pay_len = static_cast<u32>(c_sz);
  }
  write_u32_le(out_ptr, 0ULL, SCPR_RES_MAGIC);
  write_u32_le(out_ptr, 4ULL, static_cast<u32>(rc));
  write_u32_le(out_ptr, 8ULL, 32u);
  write_u32_le(out_ptr, 12ULL, static_cast<u32>(p_len));
  write_u32_le(out_ptr, 16ULL, static_cast<u32>(pay_off));
  write_u32_le(out_ptr, 20ULL, pay_len);
  write_u32_le(out_ptr, 24ULL, n_steps);
  write_u32_le(out_ptr, 28ULL, (rc == 20ULL) ? 2u : 0u);
  return rc;
}

} // namespace sundance::bv
"

/-! ## 4. Module Assembly & Closed Linker (`Kissat` + `Bitblast` + `Lrat` + `BvPoly` + `Cnf`) -/

/-- Functions elaborated in `KissatBridge` (without `Cnf` frontend externs). -/
def kissatBridgeFns : List Fn :=
  kissat_lrat_cap_fns ++ kissat_bv_guard_fns ++ kissat_bridge_fns ++
  kissat_prop_close_fns ++ kissat_prop_entry_fns

/-- Standalone bridge sub-module (`kissatBridgeModule`). -/
def kissatBridgeModule : LeanQbe.T.Module :=
  { fns := kissatBridgeFns
    externs :=
      [ ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"sundance_bv_lower_prob", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"sundance_bvpoly_try_emit", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]
    exits := [] }

/-- Combined data-pure function list (`Kissat` `418` + `Bitblast` `64` + `LratBytes` `8` +
`BvLower` + `BvPolyEmit` + `KissatBridge`). -/
def sundanceBvBackendFns : List Fn :=
  kissatFns
  ++ bitblastFns
  ++ lratBytesFns
  ++ bvLowerFns
  ++ bvPolyEmitFns
  ++ kissatBridgeFns

/-- Data-pure Sundance BV/SAT backend module leaving only `bvpoly_check_bytes` as an extern slot so
`Sundance/Src/` stays 100% free of `*Spec*` imports. -/
def sundanceBvBackendModule : LeanQbe.T.Module :=
  { fns := sundanceBvBackendFns
    externs := [⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]
    exits := [] }

/-- Link `bvPolyFns` (`GrindCheckers.BvPoly.bvpoly_fns`) ahead of `sundanceBvBackendFns` to form a
closed, `0`-extern, `0`-exit acyclic module. -/
def linkSundanceBvBackend (bvPolyFns : List Fn) : LeanQbe.T.Module :=
  { fns := bvPolyFns ++ sundanceBvBackendFns
    externs := []
    exits := [] }

/-- Combined SMT-LIB2 Prop + BV backend function list linking `Cnf.sundanceFrontendFns`. -/
def sundancePropBvFns : List Fn :=
  Cnf.sundanceFrontendFns ++ sundanceBvBackendFns ++ kissat_prop_driver_fns

/-- Data-pure SMT-LIB2 Prop + BV module (leaving only `bvpoly_check_bytes` as extern slot). -/
def sundancePropBvModule : LeanQbe.T.Module :=
  { fns := sundancePropBvFns
    externs := [⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]
    exits := [] }

/-- Link `bvPolyFns` ahead of `sundancePropBvFns` to form a closed `0`-extern, `0`-exit module. -/
def linkSundancePropBvBackend (bvPolyFns : List Fn) : LeanQbe.T.Module :=
  { fns := bvPolyFns ++ sundancePropBvFns
    externs := []
    exits := [] }

end

#guard kissatBridgeModule.checkAcyclic == true
#guard kissatBridgeModule.fns.all (fun f => f.as.length <= 6)
#guard sundanceBvBackendModule.checkAcyclic == true
#guard sundanceBvBackendModule.exits.isEmpty
#guard sundanceBvBackendModule.fns.all (fun f => f.as.length <= 6)
#guard (sundanceBvBackendModule.fns.map Fn.name).eraseDups.length ==
  sundanceBvBackendModule.fns.length
#guard sundancePropBvModule.checkAcyclic == true
#guard sundancePropBvModule.exits.isEmpty
#guard sundancePropBvModule.fns.all (fun f => f.as.length <= 6)
#guard (sundancePropBvModule.fns.map Fn.name).eraseDups.length ==
  sundancePropBvModule.fns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem lb_parse_hdr_wf : Func.Wf lbParseDimacsHeader := c0_wf_of_reify rfl
private theorem lb_parse_body_wf : Func.Wf lbParseDimacsBody := c0_wf_of_reify rfl
private theorem lb_read_lits_wf : Func.Wf lbReadAddLits := c0_wf_of_reify rfl
private theorem lb_rat_exh_wf : Func.Wf lbRatExhaustive := c0_wf_of_reify rfl
private theorem lb_rat_chk_wf : Func.Wf lbRatCheck := c0_wf_of_reify rfl
private theorem lb_rup_chk_wf : Func.Wf lbRupCheck := c0_wf_of_reify rfl
private theorem lb_chk_prf_wf : Func.Wf lbCheckPrf := c0_wf_of_reify rfl
private theorem lb_chk_bytes_wf : Func.Wf lratCheckBytes := c0_wf_of_reify rfl

private theorem lratBytesFns_wf_local : ∀ f ∈ lratBytesFns, f.Wf := by
  intro f hf
  simp only [lratBytesFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_parse_hdr_wf
  · exact lb_parse_body_wf
  · exact lb_read_lits_wf
  · exact lb_rat_exh_wf
  · exact lb_rat_chk_wf
  · exact lb_rup_chk_wf
  · exact lb_chk_prf_wf
  · exact lb_chk_bytes_wf

/-- Every function in `kissatBridgeModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem kissatBridgeModule_wf : ∀ f ∈ kissatBridgeModule.fns, f.Wf := by
  have h := append_wf kissat_lrat_cap_fns_wf kissat_bv_guard_fns_wf
  have h := append_wf h kissat_bridge_fns_wf
  have h := append_wf h kissat_prop_close_fns_wf
  exact append_wf h kissat_prop_entry_fns_wf

/-- Every function in `sundanceBvBackendModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem sundanceBvBackendModule_wf : ∀ f ∈ sundanceBvBackendModule.fns, f.Wf := by
  have h := append_wf kissatModule_wf bitblastModule_wf
  have h := append_wf h lratBytesFns_wf_local
  have h := append_wf h bvLowerModule_wf
  have h := append_wf h bvPolyEmitModule_wf
  exact append_wf h kissatBridgeModule_wf

/-- Every function in `linkSundanceBvBackend bvPolyFns` is PHOAS well-formed whenever `bvPolyFns` is
well-formed (`<= std3`). -/
theorem linkSundanceBvBackend_wf {bvPolyFns : List Fn}
    (hbvp : ∀ f ∈ bvPolyFns, f.Wf) :
    ∀ f ∈ (linkSundanceBvBackend bvPolyFns).fns, f.Wf :=
  append_wf hbvp sundanceBvBackendModule_wf

/-- Every function in `sundancePropBvModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem sundancePropBvModule_wf : ∀ f ∈ sundancePropBvModule.fns, f.Wf := by
  have h := append_wf Cnf.sundanceFrontendMod_wf sundanceBvBackendModule_wf
  exact append_wf h kissat_prop_driver_fns_wf

/-- Every function in `linkSundancePropBvBackend bvPolyFns` is PHOAS well-formed (`<= std3`). -/
theorem linkSundancePropBvBackend_wf {bvPolyFns : List Fn}
    (hbvp : ∀ f ∈ bvPolyFns, f.Wf) :
    ∀ f ∈ (linkSundancePropBvBackend bvPolyFns).fns, f.Wf :=
  append_wf hbvp sundancePropBvModule_wf

end

end LeanQbe.T.Examples.Sundance.Src.KissatBridge
