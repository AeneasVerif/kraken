/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Vibesat C0 Preprocessing, Search & Top-Level Entry (`Vibesat.Src.Search`)

`5`-function fork of `Kissat.Src.Search` (`<= 6` params per x64 `x64Frame.argRegs` ABI ceiling;
see `LeanQbe/T/Target.lean`):
- `vibesat_preprocess_m6`: calls `vibesat_xorgauss_wasm` after level-0 sweep/compact.
- `vibesat_simplify_m6`: mirror of `kissat_simplify`.
- `vibesat_search_m6`: mirror of `kissat_search` calling `vibesat_simplify_m6`.
- `vibesat_solve_bytes_wasm`: `6`-arg entry accepting caller-supplied `vm_ctx` (default Wasm
  fuel `200000000` is applied inside `vibesat_xorgauss_wasm`).
- `vibesat_solve_bytes`: `5`-arg drop-in replacement for `kissat_solve_bytes` that carves
  `WasmVmCtx` and page-aligned `wasm_mem` from the tail of `[work_ptr, work_ptr + work_cap)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Src.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! (postlude := false) search "
#include \"kissat_internal.h\"

extern u64 kissat_lucky(FullHdr *h);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern u64 kissat_sparse_collect(FullHdr *h);
extern u64 kissat_compact(FullHdr *h);
extern u64 kissat_scale_delta_probe(FullHdr *h, u64 delta);
extern u64 kissat_probe(FullHdr *h, bool initial);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern bool kissat_has_elim_candidates(FullHdr *h);
extern u64 kissat_eliminate(FullHdr *h, bool initial);
extern void kissat_classify(FullHdr *h);
extern void kissat_set_watermark(FullHdr *h, u64 kind, u64 val);
extern u64 kissat_analyze(FullHdr *h);
extern u64 kissat_reduce(FullHdr *h, bool force);
extern void kissat_switch_search_mode(FullHdr *h);
extern u64 kissat_restarting(FullHdr *h);
extern void kissat_restart(FullHdr *h);
extern u64 kissat_reorder(FullHdr *h, u64 budget);
extern void kissat_rephase(FullHdr *h);
extern u64 kissat_decide(FullHdr *h);
extern bool kissat_parse_header(u64 cnf_ptr, u64 cnf_end, KissatDimacs *d);
extern u64 kissat_fixed_bytes(u64 max_v);
extern u64 kissat_init_workspace(u64 cnf_ptr, u64 cnf_end, u64 work_base, u64 avail, u64 fuel);
extern u64 kissat_parse_dimacs_body(FullHdr *h, u64 cnf_end);
extern void kissat_extend(FullHdr *h);
extern u64 kissat_check_model(u64 cnf_ptr, u64 cnf_end, KissatDimacs *d, i8 *vals, u64 mv_max);
extern u64 vibesat_xorgauss_wasm(FullHdr *h, u64 vm_ctx);
extern u64 vibesat_card_refute(FullHdr *h);

u64 vibesat_preprocess_m6(FullHdr *h, u64 vm_ctx) {
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  u64 saved_lk_ticks = h->search_ticks;
  u64 lk = kissat_lucky(h);
  h->search_ticks = saved_lk_ticks;
  if (lk == 20ULL || lk == 10ULL) { return lk; }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (kissat_search_propagate(h) == 1ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  if (vibesat_card_refute(h) == 20ULL) { return 20ULL; }
  u64 init_units_v10 = 0ULL;
  {
    i8 *fv = (i8 *)h->values; u32 *flvl = (u32 *)h->level;
    u64 fi = 0ULL;
    while (fi < h->cur_vars) { if (flvl[fi] == 0u && fv[fi << 1] != (i8)0) {
      init_units_v10 = init_units_v10 + 1ULL; } fi = fi + 1ULL;
    }
  }
  if (h->unflushed > 0ULL || h->trail_end > 0ULL || init_units_v10 > 0ULL) {
    while (true) {
      u64 sr2 = kissat_sparse_collect(h);
      if (sr2 == 2ULL) { return 20ULL; }
      if (sr2 == 3ULL || h->oom != 0ULL) { break; }
      u64 pr2 = kissat_search_propagate(h);
      if (pr2 == 1ULL) { return 20ULL; }
      if (pr2 == 2ULL) { break; }
      if (sr2 == 0ULL && h->propagated >= h->trail_end) { break; }
    }
    h->unflushed = 0ULL;
  }
  if ((h->trail_end > 0ULL || init_units_v10 > 0ULL) && h->unassigned > 0ULL) {
    u64 cr = kissat_compact(h);
    if (cr == 20ULL) { return 20ULL; }
    if (cr != 1ULL) { return 0ULL; }
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->unassigned == 0ULL) { return 10ULL; }
  if (vm_ctx != 0ULL && h->inconsistent == 0ULL && h->cur_level == 0ULL &&
      h->dense_mode == 0ULL && h->unassigned > 0ULL) {
    u64 xg = vibesat_xorgauss_wasm(h, vm_ctx);
    if (xg == 20ULL || xg == 10ULL) { return xg; }
    if (xg == 0ULL) { return 0ULL; }
    if (h->inconsistent != 0ULL) { return 20ULL; }
    if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
    if (h->unassigned == 0ULL) { return 10ULL; }
  }
  h->probe_limit = kissat_scale_delta_probe(h, 100ULL);
  h->elim_limit = kissat_scale_delta_probe(h, 500ULL);
  if (kissat_probe(h, true) == 20ULL) { return 20ULL; }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }

  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->unassigned == 0ULL) { return 10ULL; }
  h->probe_limit = kissat_scale_delta_probe(h, 100ULL);
  h->elim_limit = kissat_scale_delta_probe(h, 500ULL);
  return 1ULL;
}

u64 vibesat_simplify_m6(FullHdr *h, bool do_probe, bool do_elim) {
  if (do_probe) {
    if (h->cur_level > 0ULL) {
      u64 sp__ = h->probing; h->probing = 1ULL;
      kissat_backtrack(h, 0ULL);
      h->probing = sp__;
    }
    if (kissat_probe(h, false) == 20ULL) { return 20ULL; }
  }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  if (do_elim && kissat_has_elim_candidates(h)) {
    if (h->cur_level > 0ULL) { kissat_backtrack(h, 0ULL); }
    if (kissat_eliminate(h, false) == 20ULL) { return 20ULL; }
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }

  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  return 1ULL;
}

u64 vibesat_search_m6(FullHdr *h) {
  u64 reorder_limit = 10000ULL;
  u64 reordered = 0ULL;
  u64 last_reduce_cfl = 0xFFFFFFFFFFFFFFFFULL;
  if (h->cur_level == 0ULL && (h->unflushed > 0ULL || h->propagated < h->trail_end)) {
    if (kissat_flush_trail(h) == 20ULL) { return 20ULL; }
  }
  u64 saved_lk_ticks = h->search_ticks;
  u64 lkr = kissat_lucky(h);
  h->search_ticks = saved_lk_ticks;
  if (lkr == 10ULL || lkr == 20ULL) { return lkr; }
  h->mode_saved_ticks = h->search_ticks;
  kissat_classify(h);
  kissat_set_watermark(h, M6_WM_PROBE_TICKS, 0ULL);
  kissat_set_watermark(h, M6_WM_ELIM_TICKS, 0ULL);
  while (true) {
    if (h->oom != 0ULL || h->fuel == 0ULL) { h->stable = 0ULL; return 0ULL; }
    u64 pr = kissat_search_propagate(h);
    if (pr == 2ULL) { h->stable = 0ULL; return 0ULL; }
    if (pr == 1ULL) {
      u64 ast = kissat_analyze(h);
      if (ast == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (ast != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if (h->unassigned == 0ULL) {
      h->stable = 0ULL;
      return 10ULL;
    } else if (h->fuel == 0ULL) {
      h->stable = 0ULL;
      return 0ULL;
    } else if (h->num_redundant > 0ULL && h->conflicts >= h->reduce_limit) {
      last_reduce_cfl = h->conflicts;
      h->fuel = h->fuel - 1ULL;
      u64 rr = kissat_reduce(h, false);
      if (rr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (rr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if ((h->stable == 0ULL) ? (h->conflicts >= h->mode_confl_lim)
                                   : (h->search_ticks >= h->mode_tick_lim)) {
      h->fuel = h->fuel - 1ULL;
      kissat_switch_search_mode(h);
    } else if (kissat_restarting(h) != 0ULL) {
      h->fuel = h->fuel - 1ULL;
      kissat_restart(h);
    } else if (h->cur_level == 0ULL && h->conflicts >= reorder_limit) {
      reordered = reordered + 1ULL;
      reorder_limit = h->conflicts + 10000ULL * reordered;
      h->fuel = h->fuel - 1ULL;
      kissat_reorder(h, 256ULL);
    } else if (h->stable != 0ULL && h->conflicts > h->rephase_limit) {
      h->fuel = h->fuel - 1ULL;
      kissat_rephase(h);
    } else if (h->conflicts != last_reduce_cfl && h->conflicts > h->probe_limit) {
      h->fuel = h->fuel - 1ULL;
      u64 sr = vibesat_simplify_m6(h, true, false);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if (h->conflicts != last_reduce_cfl && h->conflicts >= h->elim_limit &&
               (h->num_irred + h->num_binary) > 0ULL &&
               kissat_has_elim_candidates(h)) {
      h->fuel = h->fuel - 1ULL;
      u64 sr = vibesat_simplify_m6(h, false, true);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else {
      if (kissat_decide(h) == 0ULL) {
        h->stable = 0ULL;
        return (h->unassigned == 0ULL) ? 10ULL : 0ULL;
      }
    }
  }
}

u64 vibesat_solve_bytes_wasm(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                             u64 work_cap, u64 fuel, u64 vm_ctx) {
  if (fuel == 0ULL || cnf_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (cnf_len > (~0ULL) - cnf_ptr || work_cap > (~0ULL) - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + M6_HDR_TOTAL_BYTES) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 cnf_end = cnf_ptr + cnf_len;
  u64 hdr_addr = kissat_init_workspace(cnf_ptr, cnf_end, work_base, avail, fuel);
  if (hdr_addr == 0ULL) { return 0ULL; }
  FullHdr *h = (FullHdr *)hdr_addr;
  u64 pb = kissat_parse_dimacs_body(h, cnf_end);
  if (pb != 1ULL) { return pb; }
  u64 orig_mv = h->d.mv;
  u64 pp = vibesat_preprocess_m6(h, vm_ctx);
  if (pp == 20ULL) { return 20ULL; }
  u64 r = 0ULL;
  if (pp == 10ULL) {
    r = 10ULL;
  } else if (pp != 0ULL) {
    h->rng_state = 0ULL;
    r = vibesat_search_m6(h);
  }
  if (r == 10ULL) {
    kissat_extend(h);
    h->d.mv = orig_mv;
    h->bva_cap = h->max_vars - orig_mv;
    u64 ok = kissat_check_model(cnf_ptr, cnf_end, &h->d, (i8 *)h->values, orig_mv);
    return (ok == 1ULL) ? 10ULL : 0ULL;
  }
  return r;
}

u64 vibesat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                        u64 work_cap, u64 fuel) {
  if (fuel == 0ULL || cnf_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (cnf_len > (~0ULL) - cnf_ptr || work_cap > (~0ULL) - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + M6_HDR_TOTAL_BYTES) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 kissat_avail = avail;
  u64 vm_ctx = 0ULL;
  if (avail >= 1048576ULL) {
    u64 vm_ctx_addr = (work_base + avail - 32ULL) & (~31ULL);
    u64 wasm_bytes = (avail >> 2) & (~65535ULL);
    if (wasm_bytes < 524288ULL) { wasm_bytes = 524288ULL; }
    if (wasm_bytes > 16777216ULL) { wasm_bytes = 16777216ULL; }
    u64 need_kissat = M6_HDR_TOTAL_BYTES + 65536ULL;
    if (vm_ctx_addr > work_base + need_kissat + wasm_bytes) {
      u64 wasm_mem = (vm_ctx_addr - wasm_bytes) & (~15ULL);
      if (wasm_mem >= work_base + need_kissat && wasm_mem + wasm_bytes <= vm_ctx_addr) {
        u64 probe_hdr = work_base + M6_EXT_BYTES;
        u64 cand_avail = wasm_mem - work_base;
        FullHdr *ph = (FullHdr *)probe_hdr;
        if (kissat_parse_header(cnf_ptr, cnf_ptr + cnf_len, &ph->d)) {
          u64 mv = ph->d.mv;
          u64 nc = ph->d.nc;
          u64 f0 = kissat_fixed_bytes(mv);
          u64 body_avail = cand_avail - M6_EXT_BYTES;
          if (body_avail >= f0 && body_avail - f0 >= nc * 40ULL + 136ULL) {
            u64 *zp = (u64 *)wasm_mem;
            u64 zi = 0ULL;
            while (zi < 2048ULL) { zp[zi] = 0ULL; zi = zi + 1ULL; }
            u64 *vm = (u64 *)vm_ctx_addr;
            vm[0] = wasm_mem;
            vm[1] = wasm_bytes;
            vm[2] = wasm_bytes;
            vm_ctx = vm_ctx_addr;
            kissat_avail = cand_avail;
          }
        }
      }
    }
  }
  return vibesat_solve_bytes_wasm(cnf_ptr, cnf_len, work_base,
                                  kissat_avail, fuel, vm_ctx);
}
"

end

public section

kissat_src_postlude! search

end

end LeanQbe.T.Examples.Vibesat.Src.Search
