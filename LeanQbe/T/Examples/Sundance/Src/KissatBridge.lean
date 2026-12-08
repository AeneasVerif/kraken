/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Sundance.Src.BvLower
public import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.LratBytesProg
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

u64 capture_binary_lrat(const u8 *cnf_ptr, u64 cnf_len,
                        u8 *prf_out, u64 prf_cap,
                        u8 *work_ptr, u64 work_cap) {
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
  for (u32 step = 0u; step < 65536u; step = step + 1u) {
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
      if (pick == 0u) { return 0ULL; } // SAT!
      g->dec_lvl = g->dec_lvl + 1u;
      g->assign_lit(static_cast<i32>(pick), g->dec_lvl, 0u);
    }
  }
  return 0ULL;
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
  u32 n_steps = na + 1u;
  u32 step_words = na * 5u + (4u + na + sub_n_arg);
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
  write_u32_le(out_ptr, spos + 0ULL, opc);
  write_u32_le(out_ptr, spos + 4ULL, false_tid);
  write_u32_le(out_ptr, spos + 8ULL, na);
  write_u32_le(out_ptr, spos + 12ULL, sub_n_arg);
  spos = spos + 16ULL;
  for (u32 k = 0u; k < na; k = k + 1u) {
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
      if (opc != STEP_OP_ASSUME || n_prem != 0u || n_arg != 1u) { return 0ULL; }
      u32 slot = read_u32_le(cert_ptr, spos + 16ULL);
      if (slot >= pv->n_asserts || pv->get_assert(slot) != concl) { return 0ULL; }
      fact_concl[s] = concl;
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

extern \"C\" u64 sundance_bv_solve_prob(const u8 *prob_ptr, u64 prob_len,
                                        u8 *out_ptr, u64 out_cap,
                                        u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap <= pad + pv_sz + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  u8 *dyn = wbase + pv_sz;
  u64 avail = work_cap - pad - pv_sz;
  u64 aux_cap = align8_u64(avail >> 2);
  if (aux_cap < 1024ULL || avail <= aux_cap + 4096ULL) { return 0ULL; }
  u8 *aux_buf = dyn;
  u8 *sub_work = dyn + aux_cap;
  u64 sub_wcap = avail - aux_cap;
  // 1. Modular BvPoly BVP1(64) fast-path -> StepOp.subBvp (0x0085)
  u64 bvp64_len = sundance_bvpoly_try_emit(prob_ptr, prob_len, aux_buf, aux_cap,
                                           sub_work, sub_wcap);
  if (bvp64_len > 0ULL) {
    if (sundance_bv_verify_step(STEP_OP_SUB_BVP, aux_buf, bvp64_len,
                                sub_work, sub_wcap, DEFAULT_SOLVE_FUEL) == 1ULL) {
      u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_BVP, aux_buf, bvp64_len, out_ptr, out_cap);
      if (clen > 0ULL) { return 20ULL; }
    }
  }
  // 2. General 47-op BvLower BVP1(32) + Bitblast + Kissat -> StepOp.subArt (0x0088) or SAT model
  u64 bvp32_len = sundance_bv_lower_prob(prob_ptr, prob_len, aux_buf, aux_cap,
                                         sub_work, sub_wcap);
  if (bvp32_len == 0ULL) { return 0ULL; }
  u64 rc = bv_solve_bytes(aux_buf, bvp32_len, sub_work, sub_wcap, DEFAULT_SOLVE_FUEL);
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

extern \"C\" u64 sundance_sat_solve_dimacs(const u8 *cnf_ptr, u64 cnf_len,
                                           u8 *out_ptr, u64 out_cap,
                                           u8 *work_ptr, u64 work_cap) {
  if (cnf_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 rc = kissat_solve_bytes(cnf_ptr, cnf_len, wbase, avail, DEFAULT_SOLVE_FUEL);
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
    u64 prf_len = capture_binary_lrat(cnf_ptr, cnf_len, prf_dst, prf_cap, wbase, avail);
    if (prf_len == 0ULL) { return 0ULL; }
    if (lrat_check_bytes(cnf_ptr, cnf_len, prf_dst, prf_len, wbase, avail) != 1ULL) {
      return 0ULL;
    }
    write_u64_le(out_ptr, 0ULL, cnf_len);
    write_u64_le(out_ptr, 8ULL, prf_len);
    for (u64 i = 0ULL; i < cnf_len; i = i + 1ULL) {
      out_ptr[16ULL + i] = cnf_ptr[i];
    }
    return 20ULL;
  }
  return 0ULL;
}

} // namespace sundance::bv
"

/-! ## 4. Module Assembly & Closed Linker (`Kissat` + `Bitblast` + `Lrat` + `BvPoly`) -/

/-- Functions elaborated in `KissatBridge`. -/
def kissatBridgeFns : List Fn :=
  kissat_lrat_cap_fns ++ kissat_bridge_fns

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

end

#guard kissatBridgeModule.checkAcyclic == true
#guard kissatBridgeModule.fns.all (fun f => f.as.length <= 6)
#guard sundanceBvBackendModule.checkAcyclic == true
#guard sundanceBvBackendModule.exits.isEmpty
#guard sundanceBvBackendModule.fns.all (fun f => f.as.length <= 6)
#guard (sundanceBvBackendModule.fns.map Fn.name).eraseDups.length ==
  sundanceBvBackendModule.fns.length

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
theorem kissatBridgeModule_wf : ∀ f ∈ kissatBridgeModule.fns, f.Wf :=
  append_wf kissat_lrat_cap_fns_wf kissat_bridge_fns_wf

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

end

end LeanQbe.T.Examples.Sundance.Src.KissatBridge
