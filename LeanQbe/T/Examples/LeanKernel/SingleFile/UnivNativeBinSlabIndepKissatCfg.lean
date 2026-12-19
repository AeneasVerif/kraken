/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
public import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat Relocation Config & Signature Tables (`UnivNativeBinSlabIndepKissatCfg`)
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepKissatCfg leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv

@[expose] public section

def zsFullHdrDataPtrQs : List Nat :=
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
   25, 26, 27, 28, 29, 30,
   45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
   100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 117]

/-- Pointer-cell map for `FullM6Hdr` (`432` `u64` slots):
- Slot `fullHdrCurSlot` (`+2320` = `FullHdr.d.cur`): bounded pointer into `R_IN` (slack `8`).
- Slots `m6HdrExtSlots + q` for `q ∈ zsFullHdrDataPtrQs`: `41` pointers into `R_DATA`.
- All remaining `390` slots (`M6HdrExt` + scalar `FullHdr` fields): `.scal`. -/
def fullM6HdrPtrCells : Trie ZSCellKind :=
  let t0 := Trie.empty.insert 290 (.ptr 0 true)
  zsFullHdrDataPtrQs.foldl (fun t q => t.insert (288 + q) (.ptr 2 true)) t0

/-- `ZSStructDesc` for Region `1` (`R_HDR`, `3456 = 54 × 64` B). -/
def fullM6HdrDesc : ZSStructDesc :=
  { size := 3456, ptrCells := fullM6HdrPtrCells, fieldRanges := [] }

theorem fullM6HdrDesc_size : fullM6HdrDesc.size = 3456 := rfl

/-- Zero-slack 8B-aligned 3-region Kissat relocation configuration:
- Region `0` (`R_IN`): input CNF bytes (`align8 = false`, pure scalar).
- Region `1` (`R_HDR`): `FullM6Hdr` at `work_ptr` (`align8 = true`, `some fullM6HdrDesc`).
- Region `2` (`R_DATA`): carved solver arenas at `work_ptr + 3456` (`align8 = true`). -/
def kissatZSCfg : ZSCfg :=
  { regions := [
      { align8 := false, struct? := none },
      { align8 := true, struct? := some fullM6HdrDesc },
      { align8 := true, struct? := none }
    ] }

/-! ## 2. Signature Shorthands -/

abbrev zsKHdr : ZSRKind := .hdr 1 2304 2304 0
theorem kHdr_eq_2304 : zsKHdr = .hdr 1 2304 2304 0 := rfl
abbrev zsKWork : ZSRKind := .hdr 1 0 0 0
abbrev zsKInBase : ZSRKind := .hdr 0 0 0 0
abbrev zsKInPtr : ZSRKind := .ptr 0 (.bnd 0)
abbrev zsKInCur : ZSRKind := .ptr 0 (.bnd 0)
abbrev zsKDataPtr : ZSRKind := .ptr 2 .unbnd
abbrev zsKScal : ZSRKind := .scal .any

def zsKmkSig (as rs : List ZSRKind) : ZSSig := ⟨as, rs⟩

def zsKpureScalSig (nArgs nRets : Nat) : ZSSig :=
  ⟨List.replicate nArgs zsKScal, List.replicate nRets zsKScal⟩

def zsKhdrScalSig (nArgs nRets : Nat) : ZSSig :=
  ⟨zsKHdr :: List.replicate (nArgs - 1) zsKScal, List.replicate nRets zsKScal⟩

/-! ## 3. Complete `447`-Function Phase Signature Table (`kissatPhaseZSTbl`) -/

/-- Non-standard phase function signatures (`90` fns: pure-scalar, DIMACS input-buffer, and
`R_DATA` array/Kitten helpers). -/
def zsKspecialPhaseSigs : ZSSigTable := [
  ("u64_mul128", zsKpureScalSig 2 2),
  ("f64u_msb64", zsKpureScalSig 1 1),
  ("f64u_round_pack", zsKpureScalSig 2 1),
  ("f64u_add_slow", zsKpureScalSig 2 1),
  ("f64u_add", zsKpureScalSig 2 1),
  ("f64s_add", zsKpureScalSig 2 1),
  ("f64u_sub", zsKpureScalSig 2 1),
  ("f64u_mul", zsKpureScalSig 2 1),
  ("f64u_div", zsKpureScalSig 2 1),
  ("f64u_inv_u64", zsKpureScalSig 1 1),
  ("f64u_from_u64", zsKpureScalSig 1 1),
  ("f64u_to_u64", zsKpureScalSig 1 1),
  ("f64u_log10_u64", zsKpureScalSig 1 1),
  ("kissat_nlogpown", zsKpureScalSig 2 1),
  ("kissat_is_ws", zsKpureScalSig 1 1),
  ("kissat_is_digit", zsKpureScalSig 1 1),
  ("kissat_skip_ws_comments", zsKmkSig [zsKInCur, zsKInPtr] [zsKInCur]),
  ("kissat_skip_ws1", zsKmkSig [zsKInPtr, zsKHdr] [zsKScal]),
  ("kissat_read_nat", zsKmkSig [zsKInPtr, zsKHdr] [zsKScal]),
  ("kissat_parse_header", zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr] [zsKScal]),
  ("kissat_next_lit", zsKmkSig [zsKInPtr, zsKHdr] [zsKScal]),
  ("kissat_check_model", zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_skip_clause", zsKmkSig [zsKInPtr, zsKHdr] [zsKScal]),
  ("kissat_isqrt", zsKpureScalSig 1 1),
  ("kissat_ilog10", zsKpureScalSig 1 1),
  ("kissat_fill_u64", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_sort_u32", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kissat_max_u64", zsKpureScalSig 2 1),
  ("kissat_vector_sift", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_vector_radix_sort", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKDataPtr, zsKDataPtr,
    zsKScal, zsKScal] []),
  ("kissat_bump_queue_sift", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKScal, zsKScal, zsKScal] []),
  ("kissat_fixed_bytes", zsKpureScalSig 1 1),
  ("kissat_calc_max_vars", zsKpureScalSig 4 1),
  ("kissat_calc_extend_cap", zsKpureScalSig 1 1),
  ("kissat_calc_scratch_cap", zsKpureScalSig 1 1),
  ("kissat_parse_clause", zsKmkSig [zsKHdr, zsKInPtr] [zsKScal]),
  ("kissat_parse_dimacs_body_impl", zsKmkSig [zsKHdr, zsKInPtr] [zsKScal]),
  ("kissat_parse_dimacs_body", zsKmkSig [zsKHdr, zsKInPtr] [zsKScal]),
  ("kissat_collect_lit_rank", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_move_redundant_pass2", zsKmkSig [zsKHdr, zsKScal, zsKScal, zsKScal, zsKDataPtr] []),
  ("kissat_move_redundant_buffered", zsKmkSig [zsKHdr, zsKScal, zsKScal, zsKDataPtr] []),
  ("kissat_compact_queue_sift", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_reducible_less", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] [zsKScal]),
  ("kissat_reducible_sift", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_vivify_best_watch_slice", zsKmkSig [zsKHdr, zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_congruence_find", zsKmkSig [zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_congruence_emit_xor", zsKmkSig [zsKDataPtr, zsKScal, zsKScal, zsKScal,
    zsKScal] [zsKScal]),
  ("kissat_congruence_emit_xor4", zsKmkSig [zsKDataPtr, zsKScal, zsKScal, zsKScal, zsKScal,
    zsKScal] [zsKScal]),
  ("kissat_congruence_sift_pairs", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_congruence_sort_pairs", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kissat_congruence_sift_lex_pairs", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_congruence_sort_lex_pairs", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kissat_congruence_u64_sift", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_congruence_u64_sort", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kissat_congruence_bsearch_u64", zsKmkSig [zsKDataPtr, zsKScal, zsKScal, zsKScal] [zsKScal]),
  ("kissat_congruence_copy_condbin", zsKmkSig [zsKHdr, zsKScal, zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_congruence_extract_condeq", zsKmkSig [zsKDataPtr, zsKScal, zsKDataPtr,
    zsKScal] [zsKScal]),
  ("kissat_cong_save_clear_bins", zsKmkSig [zsKHdr, .optPtrOff 2, zsKScal] [zsKScal]),
  ("kissat_cong_restore_bins", zsKmkSig [zsKHdr, .optPtrOff 2, zsKScal] []),
  ("kitten_max_vars", zsKpureScalSig 1 1),
  ("kitten_add_ticks", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kitten_watch_clause", zsKmkSig [zsKDataPtr, zsKScal, zsKScal, zsKScal] []),
  ("kitten_assign", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kitten_add_clause", zsKmkSig [zsKHdr, zsKDataPtr, zsKScal] [zsKScal]),
  ("kitten_move_to_front", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kitten_backtrack", zsKmkSig [zsKDataPtr, zsKScal] []),
  ("kitten_propagate", zsKmkSig [zsKDataPtr] [zsKScal]),
  ("kitten_record_inconsistent_cid", zsKmkSig [zsKDataPtr, zsKScal] [zsKScal]),
  ("kitten_compute_failing_cid", zsKmkSig [zsKDataPtr, zsKScal] [zsKScal]),
  ("kitten_analyze_clause", zsKmkSig [zsKDataPtr, zsKScal, zsKScal] []),
  ("kitten_analyze", zsKmkSig [zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_sweep_add_imported_clause", zsKmkSig [zsKHdr, zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_def_kitten_max_vars", zsKpureScalSig 1 1),
  ("kissat_bve_collect_occurrences", zsKmkSig [zsKHdr, zsKScal, zsKDataPtr, zsKScal] [zsKScal]),
  ("kissat_factor_steps_cap", zsKpureScalSig 1 1),
  ("kissat_factor_clause_lines", zsKpureScalSig 1 1),
  ("kissat_factor_heap_up", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKDataPtr, zsKScal] []),
  ("kissat_factor_heap_down", zsKmkSig [zsKDataPtr, zsKDataPtr, zsKDataPtr, zsKScal, zsKScal] []),
  ("kissat_factor_update_literal", zsKmkSig [zsKHdr, zsKDataPtr, zsKDataPtr, zsKDataPtr,
    zsKScal, zsKScal] [zsKScal])
]

/-- First half of standard `(FullHdr *h, scalar...) → scalar/void` phase signatures (`176` fns). -/
def zsKstdPhaseSigsA : ZSSigTable := [
  ("kissat_get_watermark4", zsKhdrScalSig 1 1),
  ("kissat_set_watermark4", zsKhdrScalSig 2 0),
  ("kissat_tick_reluctant", zsKhdrScalSig 1 0),
  ("kissat_scale_delta_probe", zsKhdrScalSig 2 1),
  ("kissat_update_smooth", zsKhdrScalSig 2 0),
  ("kissat_scale_delta", zsKhdrScalSig 2 1),
  ("kissat_elim_delta_ticks", zsKhdrScalSig 2 1),
  ("kissat_lcg_next", zsKhdrScalSig 1 1),
  ("kissat_ext_get64", zsKhdrScalSig 2 1),
  ("kissat_ext_set64", zsKhdrScalSig 3 0),
  ("kissat_mode_state_init", zsKhdrScalSig 1 0),
  ("kissat_swap_averages", zsKhdrScalSig 3 0),
  ("kissat_dec_clause_count", zsKhdrScalSig 2 0),
  ("kissat_mark_added_literal", zsKhdrScalSig 2 0),
  ("kissat_arena_next", zsKhdrScalSig 2 1),
  ("kissat_allocate_clause", zsKhdrScalSig 4 1),
  ("kissat_defrag_vectors_impl", zsKhdrScalSig 1 0),
  ("kissat_push_watch_slow", zsKhdrScalSig 5 1),
  ("kissat_push_watch_impl", zsKhdrScalSig 5 1),
  ("kissat_defrag_vectors", zsKhdrScalSig 1 0),
  ("kissat_push_watch", zsKhdrScalSig 5 1),
  ("kissat_pop_watch", zsKhdrScalSig 3 0),
  ("kissat_unwatch_large", zsKhdrScalSig 3 0),
  ("kissat_has_binary", zsKhdrScalSig 3 1),
  ("kissat_remove_binary_watch", zsKhdrScalSig 3 0),
  ("kissat_delete_binary", zsKhdrScalSig 3 0),
  ("kissat_prioritize_binaries", zsKhdrScalSig 1 1),
  ("kissat_sort_binary_watches", zsKhdrScalSig 1 0),
  ("kissat_has_ternary", zsKhdrScalSig 4 1),
  ("kissat_factor_unwatch_large", zsKhdrScalSig 3 0),
  ("kissat_factor_flush_large", zsKhdrScalSig 1 0),
  ("kissat_bubble_up", zsKhdrScalSig 2 0),
  ("kissat_bubble_down", zsKhdrScalSig 2 0),
  ("kissat_push_heap", zsKhdrScalSig 2 0),
  ("kissat_pop_heap", zsKhdrScalSig 1 1),
  ("kissat_assign_at_level", zsKhdrScalSig 4 0),
  ("kissat_assign", zsKhdrScalSig 3 0),
  ("kissat_update_target_and_best_phases", zsKhdrScalSig 1 0),
  ("kissat_backtrack_without_updating_phases", zsKhdrScalSig 2 0),
  ("kissat_backtrack", zsKhdrScalSig 2 0),
  ("kissat_backtrack_after_conflict", zsKhdrScalSig 2 0),
  ("kissat_deactivate_variable", zsKhdrScalSig 3 0),
  ("kissat_new_clause", zsKhdrScalSig 4 1),
  ("kissat_new_binary_clause_raw", zsKhdrScalSig 3 1),
  ("kissat_new_binary_clause_impl", zsKhdrScalSig 3 1),
  ("kissat_new_binary_clause", zsKhdrScalSig 3 1),
  ("kissat_assign_unit", zsKhdrScalSig 2 1),
  ("kissat_tiers_init", zsKhdrScalSig 1 0),
  ("kissat_tiers_ensure_init", zsKhdrScalSig 1 0),
  ("kissat_add_ticks", zsKhdrScalSig 2 0),
  ("kissat_sync_tier_limits", zsKhdrScalSig 1 0),
  ("kissat_compute_tier_limits_mode", zsKhdrScalSig 2 0),
  ("kissat_compute_and_set_tier_limits", zsKhdrScalSig 1 0),
  ("kissat_update_tier_limits", zsKhdrScalSig 1 0),
  ("kissat_record_glue_used", zsKhdrScalSig 2 0),
  ("kissat_get_tier1_limit", zsKhdrScalSig 2 1),
  ("kissat_get_tier2_limit", zsKhdrScalSig 2 1),
  ("kissat_delaying", zsKhdrScalSig 2 1),
  ("kissat_bump_delay", zsKhdrScalSig 2 0),
  ("kissat_reduce_delay", zsKhdrScalSig 2 0),
  ("kissat_get_watermark", zsKhdrScalSig 2 1),
  ("kissat_set_watermark", zsKhdrScalSig 3 0),
  ("kissat_decision_rate_init", zsKhdrScalSig 1 0),
  ("kissat_decision_rate_update", zsKhdrScalSig 1 0),
  ("kissat_decision_rate_allow", zsKhdrScalSig 1 1),
  ("kissat_rescale_scores_impl", zsKhdrScalSig 1 0),
  ("kissat_rescale_scores", zsKhdrScalSig 1 0),
  ("kissat_bump_variable", zsKhdrScalSig 2 0),
  ("kissat_bump_score_increment", zsKhdrScalSig 1 0),
  ("kissat_reassign_queue_stamps", zsKhdrScalSig 1 0),
  ("kissat_move_to_front", zsKhdrScalSig 2 0),
  ("kissat_sort_bump_queue", zsKhdrScalSig 2 0),
  ("kissat_bump_analyzed", zsKhdrScalSig 2 0),
  ("kissat_zero_tables_part1", zsKhdrScalSig 1 0),
  ("kissat_zero_tables_part2", zsKhdrScalSig 1 0),
  ("kissat_init_header", zsKhdrScalSig 4 0),
  ("kissat_init_fresh_variable", zsKhdrScalSig 2 0),
  ("kissat_classify", zsKhdrScalSig 1 0),
  ("kissat_propagate_watch_overflow", zsKhdrScalSig 4 1),
  ("kissat_flush_delayed_slow", zsKhdrScalSig 3 1),
  ("kissat_flush_delayed_watches", zsKhdrScalSig 2 1),
  ("kissat_propagate_ignore_hot", zsKhdrScalSig 2 1),
  ("kissat_propagate_ignore", zsKhdrScalSig 2 1),
  ("kissat_search_propagate", zsKhdrScalSig 1 1),
  ("kissat_flush_trail", zsKhdrScalSig 1 1),
  ("kissat_propagate_beyond_conflicts", zsKhdrScalSig 1 1),
  ("kissat_activate_literal", zsKhdrScalSig 2 0),
  ("kissat_tumble_finish", zsKhdrScalSig 1 0),
  ("kissat_flush_binary_watches_range", zsKhdrScalSig 2 0),
  ("kissat_rewatch_clauses_range", zsKhdrScalSig 3 1),
  ("kissat_rewatch_arena_impl", zsKhdrScalSig 2 1),
  ("kissat_flush_binary_watches_impl", zsKhdrScalSig 1 0),
  ("kissat_flush_binary_watches", zsKhdrScalSig 1 0),
  ("kissat_flush_large_connected", zsKhdrScalSig 1 0),
  ("kissat_flush_large_watches_dedup", zsKhdrScalSig 1 0),
  ("kissat_flush_elim_large_clauses", zsKhdrScalSig 1 0),
  ("kissat_sparse_sweep_clause", zsKhdrScalSig 5 1),
  ("kissat_rewatch_arena", zsKhdrScalSig 2 1),
  ("kissat_move_redundant_clauses_to_end", zsKhdrScalSig 3 0),
  ("kissat_sparse_collect_impl", zsKhdrScalSig 2 1),
  ("kissat_mark_reason_clauses_impl", zsKhdrScalSig 2 0),
  ("kissat_sparse_collect", zsKhdrScalSig 1 1),
  ("kissat_sparse_collect_reduce", zsKhdrScalSig 2 1),
  ("kissat_dense_collect", zsKhdrScalSig 1 0),
  ("kissat_mark_reason_clauses", zsKhdrScalSig 2 0),
  ("kissat_compacting", zsKhdrScalSig 1 1),
  ("kissat_compact_flush_trail", zsKhdrScalSig 1 1),
  ("kissat_compact_assign_map", zsKhdrScalSig 1 1),
  ("kissat_compact_record_extend", zsKhdrScalSig 3 1),
  ("kissat_compact_binaries", zsKhdrScalSig 3 0),
  ("kissat_compact_arena", zsKhdrScalSig 2 1),
  ("kissat_compact_variables", zsKhdrScalSig 3 0),
  ("kissat_compact_queue", zsKhdrScalSig 2 0),
  ("kissat_compact_heap", zsKhdrScalSig 2 0),
  ("kissat_compact", zsKhdrScalSig 1 1),
  ("kissat_sort_reducibles", zsKhdrScalSig 2 0),
  ("kissat_reduce", zsKhdrScalSig 2 1),
  ("kissat_reduce_purge", zsKhdrScalSig 1 1),
  ("kissat_analyze_literal", zsKhdrScalSig 3 1),
  ("kissat_analyze_reason", zsKhdrScalSig 3 1),
  ("kissat_reset_analyzed", zsKhdrScalSig 1 0),
  ("kissat_large_on_the_fly_strengthen", zsKhdrScalSig 3 1),
  ("kissat_binary_on_the_fly_strengthen", zsKhdrScalSig 3 1),
  ("kissat_on_the_fly_subsume", zsKhdrScalSig 5 0),
  ("kissat_deduce_first_uip_clause", zsKhdrScalSig 1 1),
  ("kissat_minimize_mark", zsKhdrScalSig 3 0),
  ("kissat_sort_deduced_clause", zsKhdrScalSig 1 0),
  ("kissat_minimize_literal", zsKhdrScalSig 4 1),
  ("kissat_shrink_lower_literal", zsKhdrScalSig 3 1),
  ("kissat_shrink_block", zsKhdrScalSig 5 1),
  ("kissat_shrink_and_minimize_impl", zsKhdrScalSig 1 1),
  ("kissat_determine_new_level", zsKhdrScalSig 2 1),
  ("kissat_one_literal_on_conflict_level", zsKhdrScalSig 1 1),
  ("kissat_eagerly_subsume_last_learned", zsKhdrScalSig 2 0),
  ("kissat_learn_clause", zsKhdrScalSig 2 1),
  ("kissat_analyze_failed_literal", zsKhdrScalSig 1 1),
  ("kissat_restore_bump_analyzed_mode", zsKhdrScalSig 2 0),
  ("kissat_analyze_reason_side_literals", zsKhdrScalSig 1 0),
  ("kissat_analyze_core", zsKhdrScalSig 1 1),
  ("kissat_analyze", zsKhdrScalSig 1 1),
  ("kissat_next_decision_variable", zsKhdrScalSig 1 1),
  ("kissat_next_random_decision_level", zsKhdrScalSig 2 1),
  ("kissat_next_random_decision", zsKhdrScalSig 1 1),
  ("kissat_decide_core", zsKhdrScalSig 1 1),
  ("kissat_decide", zsKhdrScalSig 1 1),
  ("kissat_restarting", zsKhdrScalSig 1 1),
  ("kissat_restart", zsKhdrScalSig 1 0),
  ("kissat_switch_search_mode", zsKhdrScalSig 1 0),
  ("kissat_weaken_binary", zsKhdrScalSig 3 1),
  ("kissat_weaken_clause", zsKhdrScalSig 3 1),
  ("kissat_extend_stack", zsKhdrScalSig 1 0),
  ("kissat_unpermute_model", zsKhdrScalSig 1 0),
  ("kissat_extend", zsKhdrScalSig 1 0),
  ("kissat_lucky_order", zsKhdrScalSig 1 1),
  ("kissat_lucky_scan", zsKhdrScalSig 3 1),
  ("kissat_lucky_polar", zsKhdrScalSig 1 1),
  ("kissat_lucky", zsKhdrScalSig 1 1),
  ("kissat_vivify_unreason", zsKhdrScalSig 2 0),
  ("kissat_vivify_simplify", zsKhdrScalSig 2 1),
  ("kissat_vivify_commit", zsKhdrScalSig 4 1),
  ("kissat_vivify_mark_garbage", zsKhdrScalSig 2 0),
  ("kissat_vivify_subsumes_binary", zsKhdrScalSig 3 1),
  ("kissat_vivify_subsumes_clause", zsKhdrScalSig 3 1),
  ("kissat_recompute_and_promote", zsKhdrScalSig 2 0),
  ("kissat_vivify_deduce", zsKhdrScalSig 4 1),
  ("kissat_vivify_best_implied", zsKhdrScalSig 2 1),
  ("kissat_vivify_reestablish", zsKhdrScalSig 2 0),
  ("kissat_vivify_instantiate", zsKhdrScalSig 3 1),
  ("kissat_vivify_finish", zsKhdrScalSig 6 1),
  ("kissat_vivify_sift_counts", zsKhdrScalSig 3 0),
  ("kissat_vivify_sort_by_counts", zsKhdrScalSig 2 0)
]

/-- Second half of standard `(FullHdr *h, scalar...) → scalar/void` phase signatures (`181` fns). -/
def zsKstdPhaseSigsB : ZSSigTable := [
  ("kissat_vivify_clause", zsKhdrScalSig 2 1),
  ("kissat_vivify_tier_match", zsKhdrScalSig 3 1),
  ("kissat_vivify_collect", zsKhdrScalSig 2 1),
  ("kissat_vivify_sort_sift", zsKhdrScalSig 3 0),
  ("kissat_vivify_sort_schedule", zsKhdrScalSig 2 0),
  ("kissat_vivify_tier", zsKhdrScalSig 4 1),
  ("kissat_vivify", zsKhdrScalSig 1 1),
  ("kissat_count_watches", zsKhdrScalSig 2 1),
  ("kissat_schedule_backbone_candidates", zsKhdrScalSig 1 1),
  ("kissat_keep_backbone_candidates", zsKhdrScalSig 2 0),
  ("kissat_backbone_backtrack", zsKhdrScalSig 3 0),
  ("kissat_backbone_propagate", zsKhdrScalSig 3 1),
  ("kissat_backbone_analyze", zsKhdrScalSig 4 1),
  ("kissat_backbone_round", zsKhdrScalSig 3 1),
  ("kissat_binary_clauses_backbone", zsKhdrScalSig 2 1),
  ("kissat_transitive_less", zsKhdrScalSig 3 1),
  ("kissat_transitive_reduce_literal", zsKhdrScalSig 3 1),
  ("kissat_transitive_sort_candidates", zsKhdrScalSig 2 0),
  ("kissat_transitive_reduction", zsKhdrScalSig 2 1),
  ("kissat_tarjan_pop_scc", zsKhdrScalSig 4 1),
  ("kissat_determine_representatives", zsKhdrScalSig 1 1),
  ("kissat_substitute_eliminate_vars", zsKhdrScalSig 2 1),
  ("kissat_substitute_binaries", zsKhdrScalSig 1 1),
  ("kissat_substitute_clauses", zsKhdrScalSig 1 1),
  ("kissat_substitute", zsKhdrScalSig 1 1),
  ("kissat_count_occurrences", zsKhdrScalSig 3 1),
  ("kissat_enter_dense_mode_opts", zsKhdrScalSig 3 1),
  ("kissat_enter_dense_mode_cong", zsKhdrScalSig 1 1),
  ("kissat_enter_dense_mode_extended", zsKhdrScalSig 2 1),
  ("kissat_enter_dense_mode", zsKhdrScalSig 1 1),
  ("kissat_resume_sparse_nosort", zsKhdrScalSig 1 1),
  ("kissat_resume_sparse_mode", zsKhdrScalSig 1 1),
  ("kissat_dense_propagate_literal", zsKhdrScalSig 2 1),
  ("kissat_dense_propagate", zsKhdrScalSig 1 1),
  ("kissat_dense_flush_units", zsKhdrScalSig 1 1),
  ("kissat_watch_large_clauses", zsKhdrScalSig 1 0),
  ("kissat_forward_mark_removed_clause", zsKhdrScalSig 2 0),
  ("kissat_congruence_merge", zsKhdrScalSig 3 1),
  ("kissat_congruence_mark_trail", zsKhdrScalSig 3 0),
  ("kissat_congruence_unit_fold", zsKhdrScalSig 3 1),
  ("kissat_congruence_equiv_fold", zsKhdrScalSig 4 1),
  ("kissat_congruence_eval_equiv", zsKhdrScalSig 5 1),
  ("kissat_congruence_has_clause_k", zsKhdrScalSig 4 1),
  ("kissat_congruence_extract_xor_k", zsKhdrScalSig 6 1),
  ("kissat_congruence_try_xor_ite", zsKhdrScalSig 6 1),
  ("kissat_congruence_count_binaries", zsKhdrScalSig 1 0),
  ("kissat_congruence_match_binary", zsKhdrScalSig 4 1),
  ("kissat_congruence_extract_binaries", zsKhdrScalSig 2 1),
  ("kissat_congruence_find_units_equivs", zsKhdrScalSig 2 1),
  ("kissat_congruence_extract_and_clause", zsKhdrScalSig 5 1),
  ("kissat_congruence_extract_gates", zsKhdrScalSig 4 1),
  ("kissat_congruence_match_and", zsKhdrScalSig 4 1),
  ("kissat_congruence_match_xor", zsKhdrScalSig 4 1),
  ("kissat_congruence_ht_remove", zsKhdrScalSig 5 0),
  ("kissat_congruence_enqueue_var", zsKhdrScalSig 3 0),
  ("kissat_congruence_eval_gate", zsKhdrScalSig 6 1),
  ("kissat_congruence_worklist_extract", zsKhdrScalSig 4 1),
  ("kissat_congruence_worklist_merge", zsKhdrScalSig 4 1),
  ("kissat_congruence_forward_subsume", zsKhdrScalSig 2 1),
  ("kissat_congruence_merge_condeq", zsKhdrScalSig 6 1),
  ("kissat_congruence_extract_ites", zsKhdrScalSig 4 1),
  ("kissat_congruence", zsKhdrScalSig 2 1),
  ("kitten_init", zsKhdrScalSig 2 0),
  ("kitten_solve", zsKhdrScalSig 2 1),
  ("kitten_flip_literal", zsKhdrScalSig 2 1),
  ("kitten_save_core_to_top", zsKhdrScalSig 2 1),
  ("kissat_sweep_apply_core", zsKhdrScalSig 3 1),
  ("kissat_sweep_add_cone", zsKhdrScalSig 2 1),
  ("kissat_sweep_refine_signatures", zsKhdrScalSig 3 0),
  ("kissat_sweep_randomize_phases", zsKhdrScalSig 2 0),
  ("kissat_sweep_solve", zsKhdrScalSig 3 1),
  ("kissat_sweep_simulate", zsKhdrScalSig 3 1),
  ("kissat_sweep_refine_partition_stack", zsKhdrScalSig 3 1),
  ("kissat_sweep_backbone_units", zsKhdrScalSig 4 1),
  ("kissat_sweep_equivalence_classes", zsKhdrScalSig 4 1),
  ("kissat_sweep_substitute_arena", zsKhdrScalSig 4 1),
  ("kissat_sweep_substitute_literal", zsKhdrScalSig 3 1),
  ("kissat_sweep_schedule_inner", zsKhdrScalSig 2 0),
  ("kissat_sweep_schedule_outer", zsKhdrScalSig 2 0),
  ("kissat_sweep_next_scheduled", zsKhdrScalSig 1 1),
  ("kissat_sweep_variable", zsKhdrScalSig 3 1),
  ("kissat_sweep_collect_candidates", zsKhdrScalSig 1 1),
  ("kissat_sweep_variables", zsKhdrScalSig 3 1),
  ("kissat_sweep", zsKhdrScalSig 3 1),
  ("kissat_remove_duplicated_binaries", zsKhdrScalSig 1 1),
  ("kissat_forward_flush_large", zsKhdrScalSig 1 0),
  ("kissat_forward_reconnect_irredundant", zsKhdrScalSig 1 0),
  ("kissat_forward_scan_literal", zsKhdrScalSig 5 1),
  ("kissat_forward_check_clause", zsKhdrScalSig 2 1),
  ("kissat_forward_connect_subsumer", zsKhdrScalSig 2 0),
  ("kissat_forward_collect_and_sort", zsKhdrScalSig 1 1),
  ("kissat_forward_subsume_during_elimination", zsKhdrScalSig 2 1),
  ("kissat_find_equivalence_gate_dir", zsKhdrScalSig 4 1),
  ("kissat_find_and_gate", zsKhdrScalSig 4 1),
  ("kissat_match_ternary_clause", zsKhdrScalSig 6 1),
  ("kissat_find_ite_gate_side", zsKhdrScalSig 5 1),
  ("kissat_bve_elim_clause", zsKhdrScalSig 3 0),
  ("kissat_bve_get_ternary_clause", zsKhdrScalSig 4 1),
  ("kissat_def_certify_unit", zsKhdrScalSig 6 1),
  ("kissat_def_kitten_add_ticks", zsKhdrScalSig 2 0),
  ("kissat_def_kitten_watch", zsKhdrScalSig 5 0),
  ("kissat_def_kitten_assign", zsKhdrScalSig 3 0),
  ("kissat_def_kitten_mtf", zsKhdrScalSig 2 0),
  ("kissat_def_kitten_backtrack", zsKhdrScalSig 2 0),
  ("kissat_def_kitten_propagate", zsKhdrScalSig 1 1),
  ("kissat_def_kitten_analyze_clause", zsKhdrScalSig 3 0),
  ("kissat_def_kitten_analyze", zsKhdrScalSig 2 1),
  ("kissat_def_kitten_solve", zsKhdrScalSig 2 1),
  ("kissat_def_kitten_core", zsKhdrScalSig 1 0),
  ("kissat_def_kitten_extract_and_solve", zsKhdrScalSig 6 1),
  ("kissat_def_pick_random", zsKhdrScalSig 2 1),
  ("kissat_def_kitten_shrink_and_shuffle", zsKhdrScalSig 2 1),
  ("kissat_find_definition_dir", zsKhdrScalSig 5 0),
  ("kissat_find_gates_dir", zsKhdrScalSig 5 0),
  ("kissat_generate_resolvent_pair_lit", zsKhdrScalSig 4 1),
  ("kissat_bve_weaken_clauses", zsKhdrScalSig 4 1),
  ("kissat_bve_commit_resolvents", zsKhdrScalSig 3 1),
  ("kissat_bve_extend_need", zsKhdrScalSig 3 1),
  ("kissat_bve_weaken_unit", zsKhdrScalSig 4 1),
  ("kissat_bve_flush_units_while_connected", zsKhdrScalSig 2 1),
  ("kissat_eliminate_variable", zsKhdrScalSig 2 1),
  ("kissat_eliminate_variable_score", zsKhdrScalSig 2 1),
  ("kissat_elim_heap_up", zsKhdrScalSig 3 0),
  ("kissat_elim_heap_down", zsKhdrScalSig 3 0),
  ("kissat_elim_heap_push", zsKhdrScalSig 3 1),
  ("kissat_elim_heap_pop", zsKhdrScalSig 2 1),
  ("kissat_elim_heap_update", zsKhdrScalSig 3 0),
  ("kissat_eliminate_variables", zsKhdrScalSig 2 1),
  ("kissat_has_elim_candidates", zsKhdrScalSig 1 1),
  ("kissat_eliminate", zsKhdrScalSig 2 1),
  ("kissat_factor_count_literal_degree", zsKhdrScalSig 2 1),
  ("kissat_factor_connect_clauses", zsKhdrScalSig 1 0),
  ("kissat_factor_match_large", zsKhdrScalSig 4 1),
  ("kissat_factor_scan_candidates", zsKhdrScalSig 4 1),
  ("kissat_factor_pick_candidate", zsKhdrScalSig 3 1),
  ("kissat_factor_filter_row", zsKhdrScalSig 6 1),
  ("kissat_factor_commit", zsKhdrScalSig 2 1),
  ("kissat_factor_try_literal", zsKhdrScalSig 3 1),
  ("kissat_factor", zsKhdrScalSig 2 1),
  ("kissat_reorder_sift", zsKhdrScalSig 3 0),
  ("kissat_reorder_impl", zsKhdrScalSig 1 1),
  ("kissat_reorder", zsKhdrScalSig 2 1),
  ("kissat_probe_delta_ticks", zsKhdrScalSig 2 1),
  ("kissat_probe", zsKhdrScalSig 2 1),
  ("kissat_walk_enter_dense", zsKhdrScalSig 1 0),
  ("kissat_walk_fit_cbval", zsKhdrScalSig 3 1),
  ("kissat_walk_effort", zsKhdrScalSig 2 1),
  ("kissat_walk_init_values", zsKhdrScalSig 1 0),
  ("kissat_walk_collect_clauses", zsKhdrScalSig 1 1),
  ("kissat_walk_connect_occurrences", zsKhdrScalSig 2 1),
  ("kissat_walk_break_value", zsKhdrScalSig 3 1),
  ("kissat_walk_pick_literal", zsKhdrScalSig 3 1),
  ("kissat_walk_flip_literal", zsKhdrScalSig 4 1),
  ("kissat_walk_save_minimum", zsKhdrScalSig 3 0),
  ("kissat_walk_run", zsKhdrScalSig 1 0),
  ("kissat_warmup", zsKhdrScalSig 1 0),
  ("kissat_walk", zsKhdrScalSig 1 0),
  ("kissat_rephase", zsKhdrScalSig 1 0),
  ("kissat_preprocess", zsKhdrScalSig 1 1),
  ("kissat_simplify", zsKhdrScalSig 3 1),
  ("kissat_search", zsKhdrScalSig 1 1)
]

/-- Closed `447`-function phase signature table (all `454` fns of `kissatModule` except the `7`
init/carve/entry wrappers). -/
def kissatPhaseZSTbl : ZSSigTable :=
  zsKspecialPhaseSigs ++ zsKstdPhaseSigsA ++ zsKstdPhaseSigsB

/-! ## 4. Entry-Wrapper Signature Table (`kissatEntryZSTbl`) -/

/-- Signatures for the `6` `.hdr`-only entry/init wrappers plus the `1` carved `kissat_init_ptrs`
callee. -/
def kissatEntryWrapperZSSigs : ZSSigTable := [
  ("kissat_init_ptrs", zsKmkSig [zsKHdr, .shiftedBase 2 1152, zsKScal] []),
  ("kissat_init_arenas", zsKmkSig [zsKHdr, .shiftedBase 2 1152, zsKScal, zsKScal] []),
  ("kissat_init_arenas", zsKmkSig [zsKHdr, zsKHdr, zsKScal, zsKScal] []),
  ("kissat_init_state_impl", zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal] [zsKScal]),
  ("kissat_init_state", zsKmkSig [zsKInPtr, zsKInPtr, zsKHdr, zsKScal, zsKScal] [zsKScal]),
  ("kissat_init_workspace",
    zsKmkSig [zsKInPtr, zsKInPtr, zsKWork, .scal (.baseCap 1 0), zsKScal] [.optHdr 1 2304]),
  ("kissat_solve_bytes_seeded",
    zsKmkSig [zsKInBase, .scal (.regCap 0 0), zsKWork, .scal (.baseCap 1 0), zsKScal,
      zsKScal] [zsKScal]),
  ("kissat_solve_bytes",
    zsKmkSig [zsKInBase, .scal (.regCap 0 0), zsKWork, .scal (.baseCap 1 0), zsKScal] [zsKScal])
]

/-- Full `418`-entry callee table for `Fn.relocCheckEntry` verification of the `6` entry/init
wrappers (`kissat_init_arenas`, `kissat_init_state_impl`, `kissat_init_state`,
`kissat_init_workspace`, `kissat_solve_bytes_seeded`, `kissat_solve_bytes`). -/
def kissatEntryZSTbl : ZSSigTable :=
  kissatEntryWrapperZSSigs ++ kissatPhaseZSTbl

theorem kissatPhaseZSTbl_init_ptrs_none : zsSigTableLookup kissatPhaseZSTbl "kissat_init_ptrs"
  = [] := by
  t_kernel_rfl

theorem zsFnsRelocChecked_drop_split {cfg : ZSCfg} {tbl : ZSSigTable}
    {hintsOf : Sym → ZSBlockHints} (k n : Nat) {xs : List Fn}
    (h1 : zsFnsRelocChecked cfg tbl hintsOf ((xs.drop k).take n) = true)
    (h2 : zsFnsRelocChecked cfg tbl hintsOf (xs.drop (k + n)) = true) :
    zsFnsRelocChecked cfg tbl hintsOf (xs.drop k) = true := by
  refine zsFnsRelocChecked_take_drop n h1 ?_
  rw [List.drop_drop]; exact h2

end

#assert_std3 zsFullHdrDataPtrQs
#assert_std3 fullM6HdrPtrCells
#assert_std3 fullM6HdrDesc
#assert_std3 fullM6HdrDesc_size
#assert_std3 kissatZSCfg
#assert_std3 zsKHdr
#assert_std3 kHdr_eq_2304
#assert_std3 zsKWork
#assert_std3 zsKInBase
#assert_std3 zsKInPtr
#assert_std3 zsKInCur
#assert_std3 zsKDataPtr
#assert_std3 zsKScal
#assert_std3 zsKmkSig
#assert_std3 zsKpureScalSig
#assert_std3 zsKhdrScalSig
#assert_std3 zsKspecialPhaseSigs
#assert_std3 zsKstdPhaseSigsA
#assert_std3 zsKstdPhaseSigsB
#assert_std3 kissatPhaseZSTbl
#assert_std3 kissatEntryWrapperZSSigs
#assert_std3 kissatEntryZSTbl
#assert_std3 kissatPhaseZSTbl_init_ptrs_none
#assert_std3 zsFnsRelocChecked_drop_split

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
