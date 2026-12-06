/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.FlatLemmas

/-!
# Kissat 3-Region Relocation Configuration & Signature Tables (`Kissat.DetReloc.Cfg`)

Static 3-region buffer layout (`R_IN`, `R_HDR`, `R_DATA`) and relocation signature tables for
`kissatModule` (`447` phase functions + `6` `relocCheckEntry` init/entry wrappers = `453/454`
relocatable functions; only `kissat_init_ptrs` performs the single cross-region arena carve).

* Strictly zero `Kissat.Src.*`, `Kissat.Spec.*`, or `Kissat.Proof*` imports.
* Every region `0..2` fits inside `Vibesat`'s 5-region extension (`Fn.relocCheck_extendRegions`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

@[expose] public section

/-! ## 1. `FullM6Hdr` 3-Region Layout (`3,456 B = 2,304 B M6HdrExt + 1,152 B FullHdr`) -/

/-- Size in bytes of the `M6HdrExt` prefix (`288 × 8 = 2,304` B). -/
abbrev m6HdrExtBytes : Nat := 2304

/-- Size in bytes of `FullHdr` (`144 × 8 = 1,152` B). -/
abbrev fullHdrBytes : Nat := 1152

/-- Total size in bytes of `FullM6Hdr = M6HdrExt ++ FullHdr` (`3,456` B). -/
abbrev fullM6HdrBytes : Nat := m6HdrExtBytes + fullHdrBytes

/-- Number of 8-byte `u64` slots in `M6HdrExt` (`288`). -/
abbrev m6HdrExtSlots : Nat := m6HdrExtBytes / 8

/-- Slot index of `FullHdr.d.cur` inside `FullM6Hdr` (`288 + 2 = 290`, byte `+2320`). -/
abbrev fullHdrCurSlot : Nat := m6HdrExtSlots + 2

/-- 64-bit byte-offset shorthands matching `m6HdrExtBytes`, `fullHdrBytes`, `fullM6HdrBytes`. -/
abbrev m6HdrExtBytes64 : BitVec 64 := BitVec.ofNat 64 m6HdrExtBytes
abbrev fullHdrBytes64 : BitVec 64 := BitVec.ofNat 64 fullHdrBytes
abbrev fullM6HdrBytes64 : BitVec 64 := BitVec.ofNat 64 fullM6HdrBytes

/-- Exact `41` `u64` slot indices (relative to `FullHdr` base at byte `+m6HdrExtBytes`) holding
pointers into Region `2` (`R_DATA`). -/
def fullHdrDataPtrQs : List Nat :=
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   25, 26, 27, 28, 29, 30,
   45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117]

/-- Pointer-cell map for `FullM6Hdr` (`432` `u64` slots):
- Slot `fullHdrCurSlot` (`+2320` = `FullHdr.d.cur`): bounded pointer into `R_IN` (slack `8`).
- Slots `m6HdrExtSlots + q` for `q ∈ fullHdrDataPtrQs`: `41` pointers into `R_DATA`.
- All remaining `390` slots (`M6HdrExt` + scalar `FullHdr` fields): `.scal`. -/
def fullM6HdrPtrCells : Trie CellKind :=
  let t0 := Trie.empty.insert 290 (.ptrSlack 0 8)
  fullHdrDataPtrQs.foldl (fun t q => t.insert (288 + q) (.ptr 2 false)) t0

/-- `StructDesc` for Region `1` (`R_HDR`, `fullM6HdrBytes = 54 × 64`). -/
def fullM6HdrDesc : StructDesc :=
  { size := 3456, ptrCells := fullM6HdrPtrCells, fieldRanges := [] }

theorem fullM6HdrDesc_size : fullM6HdrDesc.size = fullM6HdrBytes := rfl

/-- 3-region Kissat relocation configuration:
- Region `0` (`R_IN`): input CNF bytes (`alignLog2 = 0`, pure scalar).
- Region `1` (`R_HDR`): `FullM6Hdr` at `work_ptr` (`alignLog2 = 6`, `some fullM6HdrDesc`).
- Region `2` (`R_DATA`): carved solver arenas at `work_ptr + fullM6HdrBytes` (`alignLog2 = 6`). -/
def kissatRelocCfg : RelocCfg :=
  { regions := [
      { alignLog2 := 0, struct? := none },
      { alignLog2 := 6, struct? := some fullM6HdrDesc },
      { alignLog2 := 6, struct? := none }
    ] }

/-! ## 2. Signature Shorthands -/

abbrev kHdr : RKind := .hdr 1 2304 2304 0
theorem kHdr_eq_m6HdrExtBytes : kHdr = .hdr 1 m6HdrExtBytes m6HdrExtBytes 0 := rfl
abbrev kWork : RKind := .hdr 1 0 0 0
abbrev kInBase : RKind := .hdr 0 0 0 0
abbrev kInPtr : RKind := .ptr 0 (.bnd 0 0)
abbrev kInCur : RKind := .ptr 0 (.bnd 0 8)
abbrev kDataPtr : RKind := .ptr 2 .unbnd
abbrev kScal : RKind := .scal .any

def mkSig (as rs : List RKind) : RelocSig := ⟨as, rs⟩

def pureScalSig (nArgs nRets : Nat) : RelocSig :=
  ⟨List.replicate nArgs kScal, List.replicate nRets kScal⟩

def hdrScalSig (nArgs nRets : Nat) : RelocSig :=
  ⟨kHdr :: List.replicate (nArgs - 1) kScal, List.replicate nRets kScal⟩

/-! ## 3. Complete `447`-Function Phase Signature Table (`kissatPhaseTbl`) -/

/-- Non-standard phase function signatures (`90` fns: pure-scalar, DIMACS input-buffer, and
`R_DATA` array/Kitten helpers). -/
def specialPhaseSigs : SigTable := [
  ("u64_mul128", pureScalSig 2 2),
  ("f64u_msb64", pureScalSig 1 1),
  ("f64u_round_pack", pureScalSig 2 1),
  ("f64u_add_slow", pureScalSig 2 1),
  ("f64u_add", pureScalSig 2 1),
  ("f64s_add", pureScalSig 2 1),
  ("f64u_sub", pureScalSig 2 1),
  ("f64u_mul", pureScalSig 2 1),
  ("f64u_div", pureScalSig 2 1),
  ("f64u_inv_u64", pureScalSig 1 1),
  ("f64u_from_u64", pureScalSig 1 1),
  ("f64u_to_u64", pureScalSig 1 1),
  ("f64u_log10_u64", pureScalSig 1 1),
  ("kissat_nlogpown", pureScalSig 2 1),
  ("kissat_is_ws", pureScalSig 1 1),
  ("kissat_is_digit", pureScalSig 1 1),
  ("kissat_skip_ws_comments", mkSig [kInCur, kInPtr] [kInCur]),
  ("kissat_skip_ws1", mkSig [kInPtr, kHdr] [kScal]),
  ("kissat_read_nat", mkSig [kInPtr, kHdr] [kScal]),
  ("kissat_parse_header", mkSig [kInPtr, kInPtr, kHdr] [kScal]),
  ("kissat_next_lit", mkSig [kInPtr, kHdr] [kScal]),
  ("kissat_check_model", mkSig [kInPtr, kInPtr, kHdr, kDataPtr, kScal] [kScal]),
  ("kissat_skip_clause", mkSig [kInPtr, kHdr] [kScal]),
  ("kissat_isqrt", pureScalSig 1 1),
  ("kissat_ilog10", pureScalSig 1 1),
  ("kissat_fill_u64", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_sort_u32", mkSig [kDataPtr, kScal] []),
  ("kissat_max_u64", pureScalSig 2 1),
  ("kissat_vector_sift", mkSig [kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_vector_radix_sort", mkSig [kDataPtr, kDataPtr, kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_bump_queue_sift", mkSig [kDataPtr, kDataPtr, kScal, kScal, kScal] []),
  ("kissat_fixed_bytes", pureScalSig 1 1),
  ("kissat_calc_max_vars", pureScalSig 4 1),
  ("kissat_calc_extend_cap", pureScalSig 1 1),
  ("kissat_calc_scratch_cap", pureScalSig 1 1),
  ("kissat_parse_clause", mkSig [kHdr, kInPtr] [kScal]),
  ("kissat_parse_dimacs_body_impl", mkSig [kHdr, kInPtr] [kScal]),
  ("kissat_parse_dimacs_body", mkSig [kHdr, kInPtr] [kScal]),
  ("kissat_collect_lit_rank", mkSig [kDataPtr, kDataPtr, kScal] [kScal]),
  ("kissat_move_redundant_pass2", mkSig [kHdr, kScal, kScal, kScal, kDataPtr] []),
  ("kissat_move_redundant_buffered", mkSig [kHdr, kScal, kScal, kDataPtr] []),
  ("kissat_compact_queue_sift", mkSig [kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_compact_heap_sift", mkSig [kDataPtr, kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_reducible_less", mkSig [kDataPtr, kScal, kScal] [kScal]),
  ("kissat_reducible_sift", mkSig [kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_vivify_best_watch_slice", mkSig [kHdr, kDataPtr, kScal, kScal] []),
  ("kissat_congruence_find", mkSig [kDataPtr, kScal] [kScal]),
  ("kissat_congruence_emit_xor", mkSig [kDataPtr, kScal, kScal, kScal, kScal] [kScal]),
  ("kissat_congruence_emit_xor4", mkSig [kDataPtr, kScal, kScal, kScal, kScal, kScal] [kScal]),
  ("kissat_congruence_sift_pairs", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_congruence_sort_pairs", mkSig [kDataPtr, kScal] []),
  ("kissat_congruence_sift_lex_pairs", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_congruence_sort_lex_pairs", mkSig [kDataPtr, kScal] []),
  ("kissat_congruence_u64_sift", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_congruence_u64_sort", mkSig [kDataPtr, kScal] []),
  ("kissat_congruence_bsearch_u64", mkSig [kDataPtr, kScal, kScal, kScal] [kScal]),
  ("kissat_congruence_copy_condbin", mkSig [kHdr, kScal, kDataPtr, kScal] [kScal]),
  ("kissat_congruence_extract_condeq", mkSig [kDataPtr, kScal, kDataPtr, kScal] [kScal]),
  ("kissat_cong_save_clear_bins", mkSig [kHdr, .optPtrOff 2, kScal] [kScal]),
  ("kissat_cong_restore_bins", mkSig [kHdr, .optPtrOff 2, kScal] []),
  ("kitten_max_vars", pureScalSig 1 1),
  ("kitten_add_ticks", mkSig [kDataPtr, kScal] []),
  ("kitten_watch_clause", mkSig [kDataPtr, kScal, kScal, kScal] []),
  ("kitten_assign", mkSig [kDataPtr, kScal, kScal] []),
  ("kitten_add_clause", mkSig [kHdr, kDataPtr, kScal] [kScal]),
  ("kitten_move_to_front", mkSig [kDataPtr, kScal] []),
  ("kitten_backtrack", mkSig [kDataPtr, kScal] []),
  ("kitten_propagate", mkSig [kDataPtr] [kScal]),
  ("kitten_record_inconsistent_cid", mkSig [kDataPtr, kScal] [kScal]),
  ("kitten_compute_failing_cid", mkSig [kDataPtr, kScal] [kScal]),
  ("kitten_analyze_clause", mkSig [kDataPtr, kScal, kScal] []),
  ("kitten_analyze", mkSig [kDataPtr, kScal] [kScal]),
  ("kissat_sweep_add_imported_clause", mkSig [kHdr, kDataPtr, kScal] [kScal]),
  ("kissat_sweep_candidate_sift", mkSig [kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_def_kitten_watch_fallback", mkSig [kDataPtr, kScal, kScal, kScal, kScal] []),
  ("kissat_def_kitten_assign_fallback", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_def_kitten_mtf_fallback", mkSig [kDataPtr, kScal] []),
  ("kissat_def_kitten_backtrack_fallback", mkSig [kDataPtr, kScal] []),
  ("kissat_def_kitten_propagate_fallback", mkSig [kDataPtr] [kScal]),
  ("kissat_def_kitten_analyze_clause_fallback", mkSig [kDataPtr, kScal, kScal] []),
  ("kissat_def_kitten_analyze_fallback", mkSig [kDataPtr, kScal] [kScal]),
  ("kissat_def_kitten_solve_fallback", mkSig [kHdr, kDataPtr, kScal] [kScal]),
  ("kissat_def_kitten_core_fallback", mkSig [kDataPtr] []),
  ("kissat_def_kitten_max_vars", pureScalSig 1 1),
  ("kissat_bve_collect_occurrences", mkSig [kHdr, kScal, kDataPtr, kScal] [kScal]),
  ("kissat_factor_steps_cap", pureScalSig 1 1),
  ("kissat_factor_clause_lines", pureScalSig 1 1),
  ("kissat_factor_heap_up", mkSig [kDataPtr, kDataPtr, kDataPtr, kScal] []),
  ("kissat_factor_heap_down", mkSig [kDataPtr, kDataPtr, kDataPtr, kScal, kScal] []),
  ("kissat_factor_update_literal", mkSig [kHdr, kDataPtr, kDataPtr, kDataPtr, kScal, kScal] [kScal])
]

/-- First half of standard `(FullHdr *h, scalar...) → scalar/void` phase signatures (`176` fns). -/
def stdPhaseSigsA : SigTable := [
  ("kissat_get_watermark4", hdrScalSig 1 1),
  ("kissat_set_watermark4", hdrScalSig 2 0),
  ("kissat_tick_reluctant", hdrScalSig 1 0),
  ("kissat_scale_delta_probe", hdrScalSig 2 1),
  ("kissat_update_smooth", hdrScalSig 2 0),
  ("kissat_scale_delta", hdrScalSig 2 1),
  ("kissat_elim_delta_ticks", hdrScalSig 2 1),
  ("kissat_lcg_next", hdrScalSig 1 1),
  ("kissat_ext_get64", hdrScalSig 2 1),
  ("kissat_ext_set64", hdrScalSig 3 0),
  ("kissat_mode_state_init", hdrScalSig 1 0),
  ("kissat_swap_averages", hdrScalSig 3 0),
  ("kissat_dec_clause_count", hdrScalSig 2 0),
  ("kissat_mark_added_literal", hdrScalSig 2 0),
  ("kissat_arena_next", hdrScalSig 2 1),
  ("kissat_allocate_clause", hdrScalSig 4 1),
  ("kissat_defrag_vectors_impl", hdrScalSig 1 0),
  ("kissat_push_watch_slow", hdrScalSig 5 1),
  ("kissat_push_watch_impl", hdrScalSig 5 1),
  ("kissat_defrag_vectors", hdrScalSig 1 0),
  ("kissat_push_watch", hdrScalSig 5 1),
  ("kissat_pop_watch", hdrScalSig 3 0),
  ("kissat_unwatch_large", hdrScalSig 3 0),
  ("kissat_has_binary", hdrScalSig 3 1),
  ("kissat_remove_binary_watch", hdrScalSig 3 0),
  ("kissat_delete_binary", hdrScalSig 3 0),
  ("kissat_prioritize_binaries", hdrScalSig 1 1),
  ("kissat_sort_binary_watches", hdrScalSig 1 0),
  ("kissat_has_ternary", hdrScalSig 4 1),
  ("kissat_factor_unwatch_large", hdrScalSig 3 0),
  ("kissat_factor_flush_large", hdrScalSig 1 0),
  ("kissat_bubble_up", hdrScalSig 2 0),
  ("kissat_bubble_down", hdrScalSig 2 0),
  ("kissat_push_heap", hdrScalSig 2 0),
  ("kissat_pop_heap", hdrScalSig 1 1),
  ("kissat_assign_at_level", hdrScalSig 4 0),
  ("kissat_assign", hdrScalSig 3 0),
  ("kissat_update_target_and_best_phases", hdrScalSig 1 0),
  ("kissat_backtrack_without_updating_phases", hdrScalSig 2 0),
  ("kissat_backtrack", hdrScalSig 2 0),
  ("kissat_backtrack_after_conflict", hdrScalSig 2 0),
  ("kissat_deactivate_variable", hdrScalSig 3 0),
  ("kissat_new_clause", hdrScalSig 4 1),
  ("kissat_new_binary_clause_raw", hdrScalSig 3 1),
  ("kissat_new_binary_clause_impl", hdrScalSig 3 1),
  ("kissat_new_binary_clause", hdrScalSig 3 1),
  ("kissat_assign_unit", hdrScalSig 2 1),
  ("kissat_tiers_init", hdrScalSig 1 0),
  ("kissat_tiers_ensure_init", hdrScalSig 1 0),
  ("kissat_add_ticks", hdrScalSig 2 0),
  ("kissat_sync_tier_limits", hdrScalSig 1 0),
  ("kissat_compute_tier_limits_mode", hdrScalSig 2 0),
  ("kissat_compute_and_set_tier_limits", hdrScalSig 1 0),
  ("kissat_update_tier_limits", hdrScalSig 1 0),
  ("kissat_record_glue_used", hdrScalSig 2 0),
  ("kissat_get_tier1_limit", hdrScalSig 2 1),
  ("kissat_get_tier2_limit", hdrScalSig 2 1),
  ("kissat_delaying", hdrScalSig 2 1),
  ("kissat_bump_delay", hdrScalSig 2 0),
  ("kissat_reduce_delay", hdrScalSig 2 0),
  ("kissat_get_watermark", hdrScalSig 2 1),
  ("kissat_set_watermark", hdrScalSig 3 0),
  ("kissat_decision_rate_init", hdrScalSig 1 0),
  ("kissat_decision_rate_update", hdrScalSig 1 0),
  ("kissat_decision_rate_allow", hdrScalSig 1 1),
  ("kissat_rescale_scores_impl", hdrScalSig 1 0),
  ("kissat_rescale_scores", hdrScalSig 1 0),
  ("kissat_bump_variable", hdrScalSig 2 0),
  ("kissat_bump_score_increment", hdrScalSig 1 0),
  ("kissat_reassign_queue_stamps", hdrScalSig 1 0),
  ("kissat_move_to_front", hdrScalSig 2 0),
  ("kissat_sort_bump_queue", hdrScalSig 2 0),
  ("kissat_bump_analyzed", hdrScalSig 2 0),
  ("kissat_zero_tables_part1", hdrScalSig 1 0),
  ("kissat_zero_tables_part2", hdrScalSig 1 0),
  ("kissat_init_header", hdrScalSig 4 0),
  ("kissat_init_fresh_variable", hdrScalSig 2 0),
  ("kissat_classify", hdrScalSig 1 0),
  ("kissat_propagate_watch_overflow", hdrScalSig 4 1),
  ("kissat_flush_delayed_slow", hdrScalSig 3 1),
  ("kissat_flush_delayed_watches", hdrScalSig 2 1),
  ("kissat_propagate_ignore_hot", hdrScalSig 2 1),
  ("kissat_propagate_ignore", hdrScalSig 2 1),
  ("kissat_search_propagate", hdrScalSig 1 1),
  ("kissat_flush_trail", hdrScalSig 1 1),
  ("kissat_propagate_beyond_conflicts", hdrScalSig 1 1),
  ("kissat_activate_literal", hdrScalSig 2 0),
  ("kissat_tumble_finish", hdrScalSig 1 0),
  ("kissat_flush_binary_watches_range", hdrScalSig 2 0),
  ("kissat_rewatch_clauses_range", hdrScalSig 3 1),
  ("kissat_rewatch_arena_impl", hdrScalSig 2 1),
  ("kissat_flush_binary_watches_impl", hdrScalSig 1 0),
  ("kissat_flush_binary_watches", hdrScalSig 1 0),
  ("kissat_flush_large_connected", hdrScalSig 1 0),
  ("kissat_flush_large_watches_dedup", hdrScalSig 1 0),
  ("kissat_flush_elim_large_clauses", hdrScalSig 1 0),
  ("kissat_sparse_sweep_clause", hdrScalSig 5 1),
  ("kissat_rewatch_arena", hdrScalSig 2 1),
  ("kissat_move_redundant_clauses_to_end", hdrScalSig 3 0),
  ("kissat_sparse_collect_impl", hdrScalSig 2 1),
  ("kissat_mark_reason_clauses_impl", hdrScalSig 2 0),
  ("kissat_sparse_collect", hdrScalSig 1 1),
  ("kissat_sparse_collect_reduce", hdrScalSig 2 1),
  ("kissat_dense_collect", hdrScalSig 1 0),
  ("kissat_mark_reason_clauses", hdrScalSig 2 0),
  ("kissat_compacting", hdrScalSig 1 1),
  ("kissat_compact_flush_trail", hdrScalSig 1 1),
  ("kissat_compact_mark_live", hdrScalSig 1 0),
  ("kissat_compact_assign_map", hdrScalSig 1 1),
  ("kissat_compact_record_extend", hdrScalSig 3 1),
  ("kissat_compact_binaries", hdrScalSig 3 0),
  ("kissat_compact_arena", hdrScalSig 2 1),
  ("kissat_compact_variables", hdrScalSig 3 0),
  ("kissat_compact_queue", hdrScalSig 2 0),
  ("kissat_compact_heap", hdrScalSig 2 0),
  ("kissat_compact", hdrScalSig 1 1),
  ("kissat_sort_reducibles", hdrScalSig 2 0),
  ("kissat_reduce", hdrScalSig 2 1),
  ("kissat_reduce_purge", hdrScalSig 1 1),
  ("kissat_analyze_literal", hdrScalSig 3 1),
  ("kissat_analyze_reason", hdrScalSig 3 1),
  ("kissat_reset_analyzed", hdrScalSig 1 0),
  ("kissat_large_on_the_fly_strengthen", hdrScalSig 3 1),
  ("kissat_binary_on_the_fly_strengthen", hdrScalSig 3 1),
  ("kissat_on_the_fly_subsume", hdrScalSig 5 0),
  ("kissat_deduce_first_uip_clause", hdrScalSig 1 1),
  ("kissat_minimize_mark", hdrScalSig 3 0),
  ("kissat_sort_deduced_clause", hdrScalSig 1 0),
  ("kissat_minimize_literal", hdrScalSig 4 1),
  ("kissat_shrink_lower_literal", hdrScalSig 3 1),
  ("kissat_shrink_block", hdrScalSig 5 1),
  ("kissat_shrink_and_minimize_impl", hdrScalSig 1 1),
  ("kissat_determine_new_level", hdrScalSig 2 1),
  ("kissat_one_literal_on_conflict_level", hdrScalSig 1 1),
  ("kissat_eagerly_subsume_last_learned", hdrScalSig 2 0),
  ("kissat_learn_clause", hdrScalSig 2 1),
  ("kissat_analyze_failed_literal", hdrScalSig 1 1),
  ("kissat_restore_bump_analyzed_mode", hdrScalSig 2 0),
  ("kissat_analyze_reason_side_literals", hdrScalSig 1 0),
  ("kissat_analyze_core", hdrScalSig 1 1),
  ("kissat_analyze", hdrScalSig 1 1),
  ("kissat_next_decision_variable", hdrScalSig 1 1),
  ("kissat_next_random_decision_level", hdrScalSig 2 1),
  ("kissat_next_random_decision", hdrScalSig 1 1),
  ("kissat_decide_core", hdrScalSig 1 1),
  ("kissat_decide", hdrScalSig 1 1),
  ("kissat_restarting", hdrScalSig 1 1),
  ("kissat_restart", hdrScalSig 1 0),
  ("kissat_switch_search_mode", hdrScalSig 1 0),
  ("kissat_weaken_binary", hdrScalSig 3 1),
  ("kissat_weaken_clause", hdrScalSig 3 1),
  ("kissat_extend_stack", hdrScalSig 1 0),
  ("kissat_unpermute_model", hdrScalSig 1 0),
  ("kissat_extend", hdrScalSig 1 0),
  ("kissat_lucky_order", hdrScalSig 1 1),
  ("kissat_lucky_scan", hdrScalSig 3 1),
  ("kissat_lucky_polar", hdrScalSig 1 1),
  ("kissat_lucky", hdrScalSig 1 1),
  ("kissat_vivify_unreason", hdrScalSig 2 0),
  ("kissat_vivify_simplify", hdrScalSig 2 1),
  ("kissat_vivify_commit", hdrScalSig 4 1),
  ("kissat_vivify_mark_garbage", hdrScalSig 2 0),
  ("kissat_vivify_subsumes_binary", hdrScalSig 3 1),
  ("kissat_vivify_subsumes_clause", hdrScalSig 3 1),
  ("kissat_recompute_and_promote", hdrScalSig 2 0),
  ("kissat_vivify_deduce", hdrScalSig 4 1),
  ("kissat_vivify_best_implied", hdrScalSig 2 1),
  ("kissat_vivify_reestablish", hdrScalSig 2 0),
  ("kissat_vivify_instantiate_check", hdrScalSig 4 1),
  ("kissat_vivify_instantiate", hdrScalSig 3 1),
  ("kissat_vivify_finish", hdrScalSig 6 1),
  ("kissat_vivify_sift_counts", hdrScalSig 3 0),
  ("kissat_vivify_sort_by_counts", hdrScalSig 2 0),
  ("kissat_vivify_has_root_lit", hdrScalSig 3 1),
  ("kissat_vivify_root_simplify", hdrScalSig 3 1),
  ("kissat_vivify_reuse_prefix", hdrScalSig 3 0)
]

/-- Second half of standard `(FullHdr *h, scalar...) → scalar/void` phase signatures (`181` fns). -/
def stdPhaseSigsB : SigTable := [
  ("kissat_vivify_clause", hdrScalSig 2 1),
  ("kissat_vivify_tier_match", hdrScalSig 3 1),
  ("kissat_vivify_collect", hdrScalSig 2 1),
  ("kissat_vivify_sort_sift", hdrScalSig 3 0),
  ("kissat_vivify_sort_schedule", hdrScalSig 2 0),
  ("kissat_vivify_tier", hdrScalSig 4 1),
  ("kissat_vivify", hdrScalSig 1 1),
  ("kissat_count_watches", hdrScalSig 2 1),
  ("kissat_schedule_backbone_candidates", hdrScalSig 1 1),
  ("kissat_keep_backbone_candidates", hdrScalSig 2 0),
  ("kissat_backbone_backtrack", hdrScalSig 3 0),
  ("kissat_backbone_propagate", hdrScalSig 3 1),
  ("kissat_backbone_analyze", hdrScalSig 4 1),
  ("kissat_backbone_round", hdrScalSig 3 1),
  ("kissat_binary_clauses_backbone", hdrScalSig 2 1),
  ("kissat_transitive_less", hdrScalSig 3 1),
  ("kissat_transitive_reduce_literal", hdrScalSig 3 1),
  ("kissat_transitive_sort_candidates", hdrScalSig 2 0),
  ("kissat_transitive_reduction", hdrScalSig 2 1),
  ("kissat_tarjan_pop_scc", hdrScalSig 4 1),
  ("kissat_determine_representatives", hdrScalSig 1 1),
  ("kissat_substitute_eliminate_vars", hdrScalSig 2 1),
  ("kissat_substitute_binaries", hdrScalSig 1 1),
  ("kissat_substitute_clauses", hdrScalSig 1 1),
  ("kissat_substitute", hdrScalSig 1 1),
  ("kissat_count_occurrences", hdrScalSig 3 1),
  ("kissat_enter_dense_mode_opts", hdrScalSig 3 1),
  ("kissat_enter_dense_mode_cong", hdrScalSig 1 1),
  ("kissat_enter_dense_mode_extended", hdrScalSig 2 1),
  ("kissat_enter_dense_mode", hdrScalSig 1 1),
  ("kissat_resume_sparse_nosort", hdrScalSig 1 1),
  ("kissat_resume_sparse_mode", hdrScalSig 1 1),
  ("kissat_dense_propagate_literal", hdrScalSig 2 1),
  ("kissat_dense_propagate", hdrScalSig 1 1),
  ("kissat_dense_propagate_unit", hdrScalSig 2 1),
  ("kissat_dense_flush_units", hdrScalSig 1 1),
  ("kissat_watch_large_clauses", hdrScalSig 1 0),
  ("kissat_forward_mark_removed_clause", hdrScalSig 2 0),
  ("kissat_congruence_merge", hdrScalSig 3 1),
  ("kissat_congruence_mark_trail", hdrScalSig 3 0),
  ("kissat_congruence_unit_fold", hdrScalSig 3 1),
  ("kissat_congruence_equiv_fold", hdrScalSig 4 1),
  ("kissat_congruence_eval_equiv", hdrScalSig 5 1),
  ("kissat_congruence_has_clause_k", hdrScalSig 4 1),
  ("kissat_congruence_extract_xor_k", hdrScalSig 6 1),
  ("kissat_congruence_try_xor_ite", hdrScalSig 6 1),
  ("kissat_congruence_count_binaries", hdrScalSig 1 0),
  ("kissat_congruence_match_binary", hdrScalSig 4 1),
  ("kissat_congruence_extract_binaries", hdrScalSig 2 1),
  ("kissat_congruence_find_units_equivs", hdrScalSig 2 1),
  ("kissat_congruence_extract_and_clause", hdrScalSig 5 1),
  ("kissat_congruence_extract_gates", hdrScalSig 4 1),
  ("kissat_congruence_match_and", hdrScalSig 4 1),
  ("kissat_congruence_match_xor", hdrScalSig 4 1),
  ("kissat_congruence_ht_remove", hdrScalSig 5 0),
  ("kissat_congruence_enqueue_var", hdrScalSig 3 0),
  ("kissat_congruence_eval_gate", hdrScalSig 6 1),
  ("kissat_congruence_worklist_extract", hdrScalSig 4 1),
  ("kissat_congruence_worklist_merge", hdrScalSig 4 1),
  ("kissat_congruence_forward_subsume", hdrScalSig 2 1),
  ("kissat_congruence_merge_condeq", hdrScalSig 6 1),
  ("kissat_congruence_extract_ites", hdrScalSig 4 1),
  ("kissat_congruence", hdrScalSig 2 1),
  ("kitten_init", hdrScalSig 2 0),
  ("kitten_solve", hdrScalSig 2 1),
  ("kitten_flip_literal", hdrScalSig 2 1),
  ("kitten_save_core_to_top", hdrScalSig 2 1),
  ("kissat_sweep_apply_core", hdrScalSig 3 1),
  ("kissat_sweep_add_cone", hdrScalSig 2 1),
  ("kissat_sweep_refine_signatures", hdrScalSig 3 0),
  ("kissat_sweep_randomize_phases", hdrScalSig 2 0),
  ("kissat_sweep_solve", hdrScalSig 3 1),
  ("kissat_sweep_flip_round", hdrScalSig 2 1),
  ("kissat_sweep_simulate", hdrScalSig 3 1),
  ("kissat_sweep_refine_partition_stack", hdrScalSig 3 1),
  ("kissat_sweep_backbone_units", hdrScalSig 4 1),
  ("kissat_sweep_equivalence_classes", hdrScalSig 4 1),
  ("kissat_sweep_substitute_arena", hdrScalSig 4 1),
  ("kissat_sweep_substitute_literal", hdrScalSig 3 1),
  ("kissat_sweep_schedule_inner", hdrScalSig 2 0),
  ("kissat_sweep_schedule_outer", hdrScalSig 2 0),
  ("kissat_sweep_next_scheduled", hdrScalSig 1 1),
  ("kissat_sweep_variable", hdrScalSig 3 1),
  ("kissat_sweep_collect_candidates", hdrScalSig 1 1),
  ("kissat_sweep_variables", hdrScalSig 3 1),
  ("kissat_sweep", hdrScalSig 3 1),
  ("kissat_remove_duplicated_binaries", hdrScalSig 1 1),
  ("kissat_forward_flush_large", hdrScalSig 1 0),
  ("kissat_forward_dense_roundtrip", hdrScalSig 1 0),
  ("kissat_forward_reconnect_irredundant", hdrScalSig 1 0),
  ("kissat_forward_scan_literal", hdrScalSig 5 1),
  ("kissat_forward_check_clause", hdrScalSig 2 1),
  ("kissat_forward_connect_subsumer", hdrScalSig 2 0),
  ("kissat_forward_collect_and_sort", hdrScalSig 1 1),
  ("kissat_forward_subsume_during_elimination", hdrScalSig 2 1),
  ("kissat_find_equivalence_gate_fallback", hdrScalSig 3 1),
  ("kissat_find_and_gate_fallback", hdrScalSig 4 1),
  ("kissat_get_ternary_clause", hdrScalSig 4 1),
  ("kissat_match_ternary_clause_fallback", hdrScalSig 6 1),
  ("kissat_find_ite_gate_side_fallback", hdrScalSig 5 1),
  ("kissat_find_if_then_else_gate_fallback", hdrScalSig 4 1),
  ("kissat_xor_gate_pattern", hdrScalSig 4 1),
  ("kissat_find_xor_gate", hdrScalSig 4 1),
  ("kissat_find_equivalence_gate_dir", hdrScalSig 4 1),
  ("kissat_find_equivalence_gate", hdrScalSig 3 1),
  ("kissat_find_and_gate", hdrScalSig 4 1),
  ("kissat_match_ternary_clause", hdrScalSig 6 1),
  ("kissat_find_ite_gate_side", hdrScalSig 5 1),
  ("kissat_find_if_then_else_gate", hdrScalSig 4 1),
  ("kissat_bve_elim_clause", hdrScalSig 3 0),
  ("kissat_bve_get_ternary_clause", hdrScalSig 4 1),
  ("kissat_def_certify_unit", hdrScalSig 6 1),
  ("kissat_find_definition_fallback", hdrScalSig 4 0),
  ("kissat_find_gates_fallback", hdrScalSig 4 0),
  ("kissat_def_kitten_add_ticks", hdrScalSig 2 0),
  ("kissat_def_kitten_watch", hdrScalSig 5 0),
  ("kissat_def_kitten_assign", hdrScalSig 3 0),
  ("kissat_def_kitten_mtf", hdrScalSig 2 0),
  ("kissat_def_kitten_backtrack", hdrScalSig 2 0),
  ("kissat_def_kitten_propagate", hdrScalSig 1 1),
  ("kissat_def_kitten_analyze_clause", hdrScalSig 3 0),
  ("kissat_def_kitten_analyze", hdrScalSig 2 1),
  ("kissat_def_kitten_solve", hdrScalSig 2 1),
  ("kissat_def_kitten_core", hdrScalSig 1 0),
  ("kissat_def_kitten_extract_and_solve", hdrScalSig 6 1),
  ("kissat_def_pick_random", hdrScalSig 2 1),
  ("kissat_def_kitten_shrink_and_shuffle", hdrScalSig 2 1),
  ("kissat_find_definition_dir", hdrScalSig 5 0),
  ("kissat_find_definition", hdrScalSig 4 0),
  ("kissat_find_gates_dir", hdrScalSig 5 0),
  ("kissat_find_gates", hdrScalSig 4 0),
  ("kissat_generate_resolvent_pair", hdrScalSig 4 1),
  ("kissat_generate_resolvent_pair_lit", hdrScalSig 4 1),
  ("kissat_bve_weaken_clauses", hdrScalSig 4 1),
  ("kissat_bve_commit_resolvents", hdrScalSig 3 1),
  ("kissat_bve_extend_need", hdrScalSig 3 1),
  ("kissat_bve_weaken_unit", hdrScalSig 4 1),
  ("kissat_bve_flush_units_while_connected", hdrScalSig 2 1),
  ("kissat_eliminate_variable", hdrScalSig 2 1),
  ("kissat_eliminate_variable_score", hdrScalSig 2 1),
  ("kissat_elim_heap_up", hdrScalSig 3 0),
  ("kissat_elim_heap_down", hdrScalSig 3 0),
  ("kissat_elim_heap_push", hdrScalSig 3 1),
  ("kissat_elim_heap_pop", hdrScalSig 2 1),
  ("kissat_elim_heap_update", hdrScalSig 3 0),
  ("kissat_elim_collect_neighbors", hdrScalSig 2 1),
  ("kissat_eliminate_variables", hdrScalSig 2 1),
  ("kissat_has_elim_candidates", hdrScalSig 1 1),
  ("kissat_eliminate", hdrScalSig 2 1),
  ("kissat_factor_count_literal_degree", hdrScalSig 2 1),
  ("kissat_factor_connect_clauses", hdrScalSig 1 0),
  ("kissat_factor_match_large", hdrScalSig 4 1),
  ("kissat_factor_scan_candidates", hdrScalSig 4 1),
  ("kissat_factor_pick_candidate", hdrScalSig 3 1),
  ("kissat_factor_filter_row", hdrScalSig 6 1),
  ("kissat_factor_commit", hdrScalSig 2 1),
  ("kissat_factor_try_literal", hdrScalSig 3 1),
  ("kissat_factor", hdrScalSig 2 1),
  ("kissat_has_factor_candidates", hdrScalSig 1 1),
  ("kissat_reorder_sift", hdrScalSig 3 0),
  ("kissat_reorder_impl", hdrScalSig 1 1),
  ("kissat_reorder", hdrScalSig 2 1),
  ("kissat_probe_delta_ticks", hdrScalSig 2 1),
  ("kissat_probe", hdrScalSig 2 1),
  ("kissat_walk_enter_dense", hdrScalSig 1 0),
  ("kissat_walk_fit_cbval", hdrScalSig 3 1),
  ("kissat_walk_effort", hdrScalSig 2 1),
  ("kissat_walk_init_values", hdrScalSig 1 0),
  ("kissat_walk_collect_clauses", hdrScalSig 1 1),
  ("kissat_walk_connect_occurrences", hdrScalSig 2 1),
  ("kissat_walk_break_value", hdrScalSig 3 1),
  ("kissat_walk_pick_literal", hdrScalSig 3 1),
  ("kissat_walk_flip_literal", hdrScalSig 4 1),
  ("kissat_walk_save_minimum", hdrScalSig 3 0),
  ("kissat_walk_run", hdrScalSig 1 0),
  ("kissat_warmup", hdrScalSig 1 0),
  ("kissat_walk", hdrScalSig 1 0),
  ("kissat_rephase", hdrScalSig 1 0),
  ("kissat_preprocess", hdrScalSig 1 1),
  ("kissat_simplify", hdrScalSig 3 1),
  ("kissat_search", hdrScalSig 1 1)
]

/-- Closed `447`-function phase signature table (all `454` fns of `kissatModule` except the `7`
init/carve/entry wrappers). -/
def kissatPhaseTbl : SigTable :=
  specialPhaseSigs ++ stdPhaseSigsA ++ stdPhaseSigsB

/-! ## 4. Entry-Wrapper Signature Table (`kissatEntryTbl`) -/

/-- Signatures for the `6` `.hdr`-only entry/init wrappers plus the `1` carved `kissat_init_ptrs`
callee. -/
def kissatEntryWrapperSigs : SigTable := [
  ("kissat_init_ptrs", mkSig [kHdr, kHdr, kScal] []),
  ("kissat_init_arenas", mkSig [kHdr, kHdr, kScal, kScal] []),
  ("kissat_init_state_impl", mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]),
  ("kissat_init_state", mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]),
  ("kissat_init_workspace",
    mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 m6HdrExtBytes]),
  ("kissat_solve_bytes_seeded",
    mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal] [kScal]),
  ("kissat_solve_bytes",
    mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal])
]

/-- Full `454`-entry callee table for `Fn.relocCheckEntry` verification of the `6` entry/init
wrappers (`kissat_init_arenas`, `kissat_init_state_impl`, `kissat_init_state`,
`kissat_init_workspace`, `kissat_solve_bytes_seeded`, `kissat_solve_bytes`). -/
def kissatEntryTbl : SigTable :=
  kissatEntryWrapperSigs ++ kissatPhaseTbl

theorem kissatPhaseTbl_init_ptrs_none : kissatPhaseTbl.lookup "kissat_init_ptrs" = none := by
  t_kernel_rfl

end

#guard kissatPhaseTbl.length == 447
#guard kissatEntryWrapperSigs.length == 7
#guard kissatEntryTbl.length == 454
#guard (kissatEntryTbl.map Prod.fst).eraseDups.length == 454

end LeanQbe.T.Examples.Kissat.DetReloc
