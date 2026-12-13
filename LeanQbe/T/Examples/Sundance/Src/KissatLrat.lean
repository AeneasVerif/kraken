/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.CdclCore
public import LeanQbe.T.Examples.Sundance.Src.BvLower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.CdclCore
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.KissatLrat`: Single-Pass Streaming CDCL + Binary `LRAT` DIMACS Adapter

Thin DIMACS front-end and Kissat-compatible `FullHdr.values` SAT model exporter over shared
`Sundance.Src.CdclCore`, returning either:
- `10ULL` (SAT, with Kissat-compatible 2-stride `i8` model exposed at `LRAT_KISSAT_EXT_BYTES`), or
- `20ULL | (prf_len << 8)` (UNSAT, with binary `LRAT` proof streamed directly into `prf_out`), or
- `0ULL` (UNKNOWN / OOM / fuel exhausted).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.KissatLrat

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.CdclCore
open LeanQbe.T.Examples.Sundance.Src.BvLower

@[expose] public section

/-! ## 1. Header (`sundance_kissat_lrat.hpp`) -/

cpp0_header! "sundance_kissat_lrat.hpp" "
#ifndef SUNDANCE_KISSAT_LRAT_HPP
#define SUNDANCE_KISSAT_LRAT_HPP

#include \"sundance_bv_types.hpp\"
#include \"sundance_cdcl_core.hpp\"

namespace sundance::bv {

static constexpr u64 LRAT_KISSAT_EXT_BYTES = 2304ULL;
static constexpr u64 LRAT_KISSAT_VALS_OFF  = 64ULL;
static constexpr u64 LRAT_CTX_BASE_OFF     = 2432ULL;

using CdclLratCtx = ::sundance::cdcl::CdclCoreCtx;

static inline bool lrat_is_ws(u8 c) {
  return c == 32u || (c >= 9u && c <= 13u);
}

optional<u64> cdcl_lrat_peek_hdr(const u8 *cnf, u64 cnf_len);
bool cdcl_lrat_parse(CdclLratCtx &g, const u8 *cnf, u64 cnf_len);

u64 sundance_cdcl_lrat_solve(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                             u8 *prf_out, u64 prf_cap_and_mode,
                             u8 *work_ptr, u64 work_cap);
u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap);
u64 capture_binary_lrat(const u8 *cnf_ptr, u64 cnf_len,
                        u8 *prf_out, u64 prf_cap,
                        u8 *work_ptr, u64 work_cap);

} // namespace sundance::bv

#endif
"

/-! ## 2. DIMACS CNF Loader & `CdclCore` Entrypoints (`kissat_lrat_solve`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) kissat_lrat_solve "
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

static optional<u32> lrat_rd_u32(CdclLratCtx &g, const u8 *buf, u64 end) {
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

bool cdcl_lrat_parse(CdclLratCtx &g, const u8 *cnf, u64 cnf_len) {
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

static void cdcl_lrat_export_sat(u8 *wbase, CdclLratCtx const &g) {
  write_u64_le(wbase, 0ULL, 0ULL);
  u8 *kh = wbase + LRAT_KISSAT_EXT_BYTES;
  write_u64_le(kh, 0ULL, static_cast<u64>(g.mv));
  write_u64_le(kh, LRAT_KISSAT_VALS_OFF, reinterpret_cast<u64>(g.lvals + 2));
}

u64 sundance_cdcl_lrat_solve(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                             u8 *prf_out, u64 prf_cap_and_mode,
                             u8 *work_ptr, u64 work_cap) {
  if (cnf_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 cnf_len = cnf_len_and_fuel & 0xFFFFFFFFULL;
  u32 fuel = static_cast<u32>(cnf_len_and_fuel >> 32);
  u32 max_confls = (fuel == 0u) ? ::sundance::cdcl::CDCL_DEFAULT_CONFLS : fuel;
  u64 prf_cap = prf_cap_and_mode & 0xFFFFFFFFULL;
  u32 mode = static_cast<u32>(prf_cap_and_mode >> 32);
  auto hdr_opt = cdcl_lrat_peek_hdr(cnf_ptr, cnf_len);
  if (!hdr_opt.has_value()) { return 0ULL; }
  u32 hdr_mv = static_cast<u32>(hdr_opt.value_unchecked() >> 32);
  u32 hdr_nc = static_cast<u32>(hdr_opt.value_unchecked() & 0xFFFFFFFFULL);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 ctx_end = LRAT_CTX_BASE_OFF + align8_u64(static_cast<u64>(sizeof(CdclLratCtx)));
  if (work_cap <= pad + ctx_end + 4096ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  CdclLratCtx *g = reinterpret_cast<CdclLratCtx *>(wbase + LRAT_CTX_BASE_OFF);
  if (!::sundance::cdcl::cdcl_core_carve_fixed(g, wbase + ctx_end, avail - ctx_end,
                                               hdr_mv, hdr_nc)) {
    return 0ULL;
  }
  g->prf_out     = prf_out;
  g->prf_pos     = 0ULL;
  g->prf_cap     = prf_cap;
  g->mode        = mode;
  g->enable_lrat = 1u;
  if (!cdcl_lrat_parse(*g, cnf_ptr, cnf_len) || g->mv != hdr_mv || g->nc != hdr_nc) {
    return 0ULL;
  }
  u64 rc = ::sundance::cdcl::cdcl_core_solve_loaded(*g, max_confls, 1u);
  if (rc == 10ULL) {
    cdcl_lrat_export_sat(wbase, *g);
    return 10ULL;
  }
  if (rc == 20ULL) { return 20ULL | (g->prf_pos << 8); }
  return 0ULL;
}

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap) {
  if (cnf_len > 0xFFFFFFFFULL) { return 0ULL; }
  u64 prf_cap = prf_cap_and_fuel & 0xFFFFFFFFULL;
  u64 fuel = prf_cap_and_fuel >> 32;
  u64 res = sundance_cdcl_lrat_solve(
      cnf_ptr, cnf_len | (fuel << 32), prf_out, prf_cap | (1ULL << 32),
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

/-- Callee-first topological function list of `Sundance.Src.KissatLrat` (uniting `cdclCoreFns` +
`kissat_lrat_solve_fns`). -/
def kissatLratFns : List Fn :=
  cdclCoreFns ++ kissat_lrat_solve_fns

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
  append_wf cdclCoreFns_wf kissat_lrat_solve_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.KissatLrat
