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
# Kissat C0 Preprocessing, Main CDCL Search Loop & Top-Level Entry (`Src/Search.lean`)

Mirrors upstream `kissat/src/preprocess.c, search.c, internal.c`
(`5` live functions, DAG level `L7`):
- `kissat_preprocess` (R4: `kissat_preprocess`)
- `kissat_simplify` (R4: `kissat_simplify`)
- `kissat_search` (R4: `kissat_search`)
- `kissat_solve_bytes_seeded`
- `kissat_solve_bytes` (R4: `kissat_solve_bytes`)-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Src.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

kissat_c0! search "#include \"kissat_internal.h\"

extern u64 kissat_check_model(u64 cnf_ptr, u64 cnf_end, KissatDimacs *d, i8 *vals, u64 mv_max);
extern u64 kissat_scale_delta_probe(FullHdr *h, u64 delta);
extern void kissat_backtrack(FullHdr *h, u64 target_lvl);
extern void kissat_set_watermark(FullHdr *h, u64 kind, u64 val);
extern u64 kissat_init_workspace(u64 cnf_ptr, u64 cnf_end, u64 work_base, u64 avail, u64 fuel);
extern void kissat_classify(FullHdr *h);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_flush_trail(FullHdr *h);
extern u64 kissat_parse_dimacs_body(FullHdr *h, u64 cnf_end);
extern u64 kissat_sparse_collect(FullHdr *h);
extern u64 kissat_compact(FullHdr *h);
extern u64 kissat_reduce(FullHdr *h, bool force);
extern u64 kissat_analyze(FullHdr *h);
extern u64 kissat_decide(FullHdr *h);
extern u64 kissat_restarting(FullHdr *h);
extern void kissat_restart(FullHdr *h);
extern void kissat_switch_search_mode(FullHdr *h);
extern void kissat_extend(FullHdr *h);
extern u64 kissat_lucky(FullHdr *h);
extern bool kissat_has_elim_candidates(FullHdr *h);
extern u64 kissat_eliminate(FullHdr *h, bool initial);
extern u64 kissat_reorder(FullHdr *h, u64 budget);
extern u64 kissat_probe(FullHdr *h, bool initial);
extern void kissat_rephase(FullHdr *h);

u64 kissat_preprocess(FullHdr *h) {
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  u64 saved_lk_ticks = h->search_ticks;
  u64 lk = kissat_lucky(h);
  h->search_ticks = saved_lk_ticks;
  if (lk == 20ULL || lk == 10ULL) { return lk; }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (kissat_search_propagate(h) == 1ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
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

u64 kissat_simplify(FullHdr *h, bool do_probe, bool do_elim) {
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

u64 kissat_search(FullHdr *h) {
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
      u64 sr = kissat_simplify(h, true, false);
      if (sr == 20ULL) { h->stable = 0ULL; return 20ULL; }
      if (sr != 1ULL) { h->stable = 0ULL; return 0ULL; }
    } else if (h->conflicts != last_reduce_cfl && h->conflicts >= h->elim_limit &&
               (h->num_irred + h->num_binary) > 0ULL &&
               kissat_has_elim_candidates(h)) {
      h->fuel = h->fuel - 1ULL;
      u64 sr = kissat_simplify(h, false, true);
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

u64 kissat_solve_bytes_seeded(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                              u64 work_cap, u64 fuel, u64 seed) {
  if (fuel == 0ULL || cnf_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (cnf_len > (~0ULL) - cnf_ptr || work_cap > (~0ULL) - work_ptr) { return 0ULL; }
  // -- intentional deviation: fixed-workspace ABI (8B-align + 2304B M6HdrExt + FullHdr).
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
  u64 pp = kissat_preprocess(h);
  if (pp == 20ULL) { return 20ULL; }
  u64 r = 0ULL;
  if (pp == 10ULL) {
    r = 10ULL;
  } else if (pp != 0ULL) {
    h->rng_state = seed & 0xFFFFFFFFULL;
    r = kissat_search(h);
  }
  if (r == 10ULL) {
    kissat_extend(h);
    h->d.mv = orig_mv;
    h->bva_cap = h->max_vars - orig_mv;
    // -- intentional deviation: mandatory kissat_check_model SAT guard unless seed bit 63.
    if ((seed >> 63) == 0ULL) {
      u64 ok = kissat_check_model(cnf_ptr, cnf_end, &h->d, (i8 *)h->values, orig_mv);
      return (ok == 1ULL) ? 10ULL : 0ULL;
    }
    return 10ULL;
  }
  return r;
}

u64 kissat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr, u64 work_cap, u64 fuel) {
  return kissat_solve_bytes_seeded(cnf_ptr, cnf_len, work_ptr, work_cap, fuel, 0ULL);
}
"

end

end LeanQbe.T.Examples.Kissat.Src.Search
