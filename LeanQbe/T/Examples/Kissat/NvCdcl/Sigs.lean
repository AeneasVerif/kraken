/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard
public import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.NvKit.SigsCommon

/-!
# Literal Signature Table & Membership Bridges for `Src.Full.kissatModule` (`NvCdcl.Sigs`)

Zero `Kissat.Proof.*` imports (`<= std3`, arch-free).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.NvCdcl

open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src.Full

public section

/-- Literal `454`-entry signature table matching `Src.Full.kissatModule.fns` 1-to-1. -/
@[expose] def kissatSigs : List SigEntry :=
  [("f64u_msb64", [i64], [i64]), ("f64u_round_pack", [i64, i64], [i64]), ("f64u_add_slow", [i64,
  i64], [i64]), ("f64u_add", [i64, i64], [i64]), ("f64u_sub", [i64, i64], [i64]), ("f64u_mul",
  [i64, i64], [i64]), ("f64u_div", [i64, i64], [i64]), ("f64u_inv_u64", [i64], [i64]),
  ("f64u_from_u64", [i64], [i64]), ("f64u_to_u64", [i64], [i64]), ("u64_mul128", [i64, i64], [i64,
  i64]), ("f64s_add", [i64, i64], [i64]), ("f64u_log10_u64", [i64], [i64]), ("kissat_nlogpown",
  [i64, i64], [i64]), ("kissat_get_watermark4", [i64], [i64]), ("kissat_set_watermark4", [i64,
  i64], []), ("kissat_is_ws", [i64], [.bool]), ("kissat_is_digit", [i64], [.bool]),
  ("kissat_skip_ws_comments", [i64, i64], [i64]), ("kissat_skip_ws1", [i64, i64], [.bool]),
  ("kissat_read_nat", [i64, i64], [.bool]), ("kissat_parse_header", [i64, i64, i64], [.bool]),
  ("kissat_next_lit", [i64, i64], [i64]), ("kissat_check_model", [i64, i64, i64, i64, i64], [i64]),
  ("kissat_skip_clause", [i64, i64], [.bool]), ("kissat_isqrt", [i64], [i64]), ("kissat_ilog10",
  [i64], [i64]), ("kissat_tick_reluctant", [i64], []), ("kissat_scale_delta_probe", [i64, i64],
  [i64]), ("kissat_update_smooth", [i64, i64], []), ("kissat_scale_delta", [i64, i64], [i64]),
  ("kissat_fill_u64", [i64, i64, i64], []), ("kissat_sort_u32", [i64, i32], []), ("kissat_max_u64",
  [i64, i64], [i64]), ("kissat_elim_delta_ticks", [i64, .bool], [i64]), ("kissat_lcg_next", [i64],
  [i64]), ("kissat_ext_get64", [i64, i64], [i64]), ("kissat_ext_set64", [i64, i64, i64], []),
  ("kissat_dec_clause_count", [i64, i32], []), ("kissat_mark_added_literal", [i64, i32], []),
  ("kissat_mode_state_init", [i64], []), ("kissat_swap_averages", [i64, i64, i64], []),
  ("kissat_arena_next", [i64, i32], [i32]), ("kissat_allocate_clause", [i64, i32, i32, .bool],
  [i64]), ("kissat_vector_sift", [i64, i64, i64, i64], []), ("kissat_vector_radix_sort", [i64, i64,
  i64, i64, i64, i64], []), ("kissat_defrag_vectors_impl", [i64], []), ("kissat_push_watch_slow",
  [i64, i32, i32, i32, i32], [.bool]), ("kissat_push_watch_impl", [i64, i32, i32, i32, i32],
  [.bool]), ("kissat_defrag_vectors", [i64], []), ("kissat_push_watch", [i64, i32, i32, i32, i32],
  [.bool]), ("kissat_pop_watch", [i64, i32, i32], []), ("kissat_unwatch_large", [i64, i32, i32],
  []), ("kissat_has_binary", [i64, i32, i32], [.bool]), ("kissat_remove_binary_watch", [i64, i32,
  i32], []), ("kissat_delete_binary", [i64, i32, i32], []), ("kissat_prioritize_binaries", [i64],
  [.bool]), ("kissat_sort_binary_watches", [i64], []), ("kissat_has_ternary", [i64, i32, i32, i32],
  [.bool]), ("kissat_factor_unwatch_large", [i64, i32, i32], []), ("kissat_factor_flush_large",
  [i64], []), ("kissat_bubble_up", [i64, i32], []), ("kissat_bubble_down", [i64, i32], []),
  ("kissat_push_heap", [i64, i32], []), ("kissat_pop_heap", [i64], [i64]),
  ("kissat_deactivate_variable", [i64, i32, i32], []), ("kissat_assign_at_level", [i64, i32, i32,
  i32], []), ("kissat_assign", [i64, i32, i32], []), ("kissat_update_target_and_best_phases",
  [i64], []), ("kissat_backtrack_without_updating_phases", [i64, i64], []), ("kissat_backtrack",
  [i64, i64], []), ("kissat_backtrack_after_conflict", [i64, i64], []), ("kissat_new_clause", [i64,
  i32, i32, .bool], [i64]), ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
  ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]), ("kissat_new_binary_clause", [i64, i32,
  i32], [i64]), ("kissat_assign_unit", [i64, i32], [.bool]), ("kissat_tiers_init", [i64], []),
  ("kissat_tiers_ensure_init", [i64], []), ("kissat_add_ticks", [i64, i64], []),
  ("kissat_sync_tier_limits", [i64], []), ("kissat_compute_tier_limits_mode", [i64, i64], []),
  ("kissat_compute_and_set_tier_limits", [i64], []), ("kissat_update_tier_limits", [i64], []),
  ("kissat_record_glue_used", [i64, i64], []), ("kissat_get_tier1_limit", [i64, .bool], [i64]),
  ("kissat_get_tier2_limit", [i64, .bool], [i64]), ("kissat_delaying", [i64, i64], [.bool]),
  ("kissat_bump_delay", [i64, i64], []), ("kissat_reduce_delay", [i64, i64], []),
  ("kissat_get_watermark", [i64, i64], [i64]), ("kissat_set_watermark", [i64, i64, i64], []),
  ("kissat_decision_rate_init", [i64], []), ("kissat_decision_rate_update", [i64], []),
  ("kissat_decision_rate_allow", [i64], [.bool]), ("kissat_rescale_scores_impl", [i64], []),
  ("kissat_rescale_scores", [i64], []), ("kissat_bump_variable", [i64, i32], []),
  ("kissat_bump_score_increment", [i64], []), ("kissat_reassign_queue_stamps", [i64], []),
  ("kissat_move_to_front", [i64, i32], []), ("kissat_bump_queue_sift", [i64, i64, i64, i64, i64],
  []), ("kissat_sort_bump_queue", [i64, i64], []), ("kissat_bump_analyzed", [i64, .bool], []),
  ("kissat_zero_tables_part1", [i64], []), ("kissat_zero_tables_part2", [i64], []),
  ("kissat_fixed_bytes", [i64], [i64]), ("kissat_init_ptrs", [i64, i64, i64], []),
  ("kissat_init_header", [i64, i64, i64, i64], []), ("kissat_calc_max_vars", [i64, i64, i64, i64],
  [i64]), ("kissat_calc_extend_cap", [i64], [i64]), ("kissat_calc_scratch_cap", [i64], [i64]),
  ("kissat_init_arenas", [i64, i64, i64, i64], []), ("kissat_init_state_impl", [i64, i64, i64, i64,
  i64], [.bool]), ("kissat_init_state", [i64, i64, i64, i64, i64], [.bool]),
  ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), ("kissat_init_fresh_variable", [i64,
  i32], []), ("kissat_classify", [i64], []), ("kissat_propagate_watch_overflow", [i64, i32, i32,
  i32], [.bool]), ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
  ("kissat_flush_delayed_watches", [i64, i64], [.bool]), ("kissat_propagate_ignore_hot", [i64,
  i64], [i64]), ("kissat_propagate_ignore", [i64, i64], [i64]), ("kissat_search_propagate", [i64],
  [i64]), ("kissat_flush_trail", [i64], [i64]), ("kissat_propagate_beyond_conflicts", [i64],
  [i64]), ("kissat_activate_literal", [i64, i32], []), ("kissat_parse_clause", [i64, i64], [i64]),
  ("kissat_tumble_finish", [i64], []), ("kissat_parse_dimacs_body_impl", [i64, i64], [i64]),
  ("kissat_parse_dimacs_body", [i64, i64], [i64]), ("kissat_collect_lit_rank", [i64, i64, i32],
  [i64]), ("kissat_flush_binary_watches_range", [i64, i64], []), ("kissat_rewatch_clauses_range",
  [i64, i64, i64], [.bool]), ("kissat_rewatch_arena_impl", [i64, i64], [.bool]),
  ("kissat_watch_large_clauses", [i64], []), ("kissat_flush_large_connected", [i64], []),
  ("kissat_flush_large_watches_dedup", [i64], []), ("kissat_flush_elim_large_clauses", [i64], []),
  ("kissat_flush_binary_watches_impl", [i64], []), ("kissat_flush_binary_watches", [i64], []),
  ("kissat_sparse_sweep_clause", [i64, i64, i64, i32, .bool], [i64]), ("kissat_rewatch_arena",
  [i64, i64], [.bool]), ("kissat_move_redundant_pass2", [i64, i64, i64, i64, i64], []),
  ("kissat_move_redundant_buffered", [i64, i64, i64, i64], []),
  ("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []), ("kissat_sparse_collect_impl",
  [i64, .bool], [i64]), ("kissat_mark_reason_clauses_impl", [i64, .bool], []),
  ("kissat_sparse_collect_reduce", [i64, .bool], [i64]), ("kissat_sparse_collect", [i64], [i64]),
  ("kissat_dense_collect", [i64], []), ("kissat_mark_reason_clauses", [i64, .bool], []),
  ("kissat_compacting", [i64], [.bool]), ("kissat_compact_flush_trail", [i64], [i64]),
  ("kissat_compact_mark_live", [i64], []), ("kissat_compact_assign_map", [i64], [i64]),
  ("kissat_compact_record_extend", [i64, i64, i64], [.bool]), ("kissat_compact_binaries", [i64,
  i64, i64], []), ("kissat_compact_arena", [i64, i64], [i64]), ("kissat_compact_variables", [i64,
  i64, i64], []), ("kissat_compact_queue_sift", [i64, i64, i64, i64], []), ("kissat_compact_queue",
  [i64, i64], []), ("kissat_compact_heap_sift", [i64, i64, i64, i64, i64], []),
  ("kissat_compact_heap", [i64, i64], []), ("kissat_compact", [i64], [i64]),
  ("kissat_reducible_less", [i64, i32, i32], [.bool]), ("kissat_reducible_sift", [i64, i64, i64,
  i64], []), ("kissat_sort_reducibles", [i64, i64], []), ("kissat_reduce", [i64, .bool], [i64]),
  ("kissat_reduce_purge", [i64], [i64]), ("kissat_analyze_literal", [i64, i32, i32], [.bool]),
  ("kissat_analyze_reason", [i64, i32, i32], [.bool]), ("kissat_reset_analyzed", [i64], []),
  ("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]),
  ("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]), ("kissat_on_the_fly_subsume",
  [i64, i32, i64, i64, .bool], []), ("kissat_deduce_first_uip_clause", [i64], [i64]),
  ("kissat_minimize_mark", [i64, i32, i8], []), ("kissat_sort_deduced_clause", [i64], []),
  ("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool]), ("kissat_shrink_lower_literal",
  [i64, i32, i32], [.bool]), ("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]),
  ("kissat_shrink_and_minimize_impl", [i64], [i64]), ("kissat_determine_new_level", [i64, i64],
  [i64]), ("kissat_one_literal_on_conflict_level", [i64], [i64]),
  ("kissat_eagerly_subsume_last_learned", [i64, i64], []), ("kissat_learn_clause", [i64, i64],
  [i64]), ("kissat_analyze_failed_literal", [i64], [i64]), ("kissat_restore_bump_analyzed_mode",
  [i64, .bool], []), ("kissat_analyze_reason_side_literals", [i64], []), ("kissat_analyze_core",
  [i64], [i64]), ("kissat_analyze", [i64], [i64]), ("kissat_next_decision_variable", [i64], [i64]),
  ("kissat_next_random_decision_level", [i64, i64], [i64]), ("kissat_next_random_decision", [i64],
  [i64]), ("kissat_decide_core", [i64], [i64]), ("kissat_decide", [i64], [i64]),
  ("kissat_restarting", [i64], [i64]), ("kissat_restart", [i64], []), ("kissat_switch_search_mode",
  [i64], []), ("kissat_weaken_binary", [i64, i32, i32], [.bool]), ("kissat_weaken_clause", [i64,
  i32, i32], [.bool]), ("kissat_extend_stack", [i64], []), ("kissat_unpermute_model", [i64], []),
  ("kissat_extend", [i64], []), ("kissat_lucky_order", [i64], [i64]), ("kissat_lucky_scan", [i64,
  .bool, .bool], [i64]), ("kissat_lucky_polar", [i64], [i64]), ("kissat_lucky", [i64], [i64]),
  ("kissat_vivify_unreason", [i64, i32], []), ("kissat_vivify_best_watch_slice", [i64, i64, i32,
  i32], []), ("kissat_vivify_simplify", [i64, i32], [i64]), ("kissat_vivify_commit", [i64, i32,
  i32, i32], [i64]), ("kissat_vivify_mark_garbage", [i64, i32], []),
  ("kissat_vivify_subsumes_binary", [i64, i32, i32], [.bool]), ("kissat_vivify_subsumes_clause",
  [i64, i32, .bool], [.bool]), ("kissat_recompute_and_promote", [i64, i32], []),
  ("kissat_vivify_deduce", [i64, i32, i32, i32], [i32]), ("kissat_vivify_best_implied", [i64, i32],
  [i32]), ("kissat_vivify_reestablish", [i64, i32], []), ("kissat_vivify_instantiate_check", [i64,
  i32, i32, i32], [.bool]), ("kissat_vivify_instantiate", [i64, i32, i32], [i64]),
  ("kissat_vivify_finish", [i64, i32, i32, .bool, i32, .bool], [i64]),
  ("kissat_vivify_sift_counts", [i64, i64, i64], []), ("kissat_vivify_sort_by_counts", [i64, i32],
  []), ("kissat_vivify_has_root_lit", [i64, i32, i32], [.bool]), ("kissat_vivify_root_simplify",
  [i64, i32, i32], [i64]), ("kissat_vivify_reuse_prefix", [i64, i32, i32], []),
  ("kissat_vivify_clause", [i64, i32], [i64]), ("kissat_vivify_tier_match", [i64, i32, i64],
  [.bool]), ("kissat_vivify_collect", [i64, i64], [i64]), ("kissat_vivify_sort_sift", [i64, i64,
  i64], []), ("kissat_vivify_sort_schedule", [i64, i64], []), ("kissat_vivify_tier", [i64, i64,
  i64, i64], [i64]), ("kissat_vivify", [i64], [i64]), ("kissat_schedule_backbone_candidates",
  [i64], [i64]), ("kissat_keep_backbone_candidates", [i64, i64], []), ("kissat_backbone_backtrack",
  [i64, i64, i64], []), ("kissat_backbone_propagate", [i64, i64, .bool], [.bool]),
  ("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]), ("kissat_backbone_round", [i64, i64,
  .bool], [i64]), ("kissat_binary_clauses_backbone", [i64, i64], [i64]), ("kissat_count_watches",
  [i64, i32], [i64]), ("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]),
  ("kissat_transitive_less", [i64, i32, i32], [.bool]), ("kissat_transitive_sort_candidates", [i64,
  i64], []), ("kissat_transitive_reduction", [i64, i64], [i64]), ("kissat_tarjan_pop_scc", [i64,
  i32, i32, i32], [.bool]), ("kissat_determine_representatives", [i64], [i64]),
  ("kissat_substitute_eliminate_vars", [i64, i64], [.bool]), ("kissat_substitute_binaries", [i64],
  [.bool]), ("kissat_substitute_clauses", [i64], [.bool]), ("kissat_substitute", [i64], [i64]),
  ("kissat_count_occurrences", [i64, i32, i64], [i64]), ("kissat_enter_dense_mode_opts", [i64,
  .bool, .bool], [.bool]), ("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]),
  ("kissat_enter_dense_mode_cong", [i64], [.bool]), ("kissat_enter_dense_mode", [i64], [.bool]),
  ("kissat_resume_sparse_nosort", [i64], [i64]), ("kissat_resume_sparse_mode", [i64], [i64]),
  ("kissat_dense_propagate_literal", [i64, i32], [.bool]), ("kissat_dense_propagate", [i64],
  [.bool]), ("kissat_dense_propagate_unit", [i64, i32], [.bool]), ("kissat_dense_flush_units",
  [i64], [.bool]), ("kissat_forward_mark_removed_clause", [i64, i32], []),
  ("kissat_congruence_find", [i64, i32], [i32]), ("kissat_congruence_merge", [i64, i32, i32],
  [.bool]), ("kissat_congruence_mark_trail", [i64, i64, i32], []), ("kissat_congruence_unit_fold",
  [i64, i32, i32], [i64]), ("kissat_congruence_enqueue_var", [i64, i64, i32], []),
  ("kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64]), ("kissat_congruence_eval_equiv",
  [i64, i32, i32, i32, i64], [i64]), ("kissat_congruence_emit_xor", [i64, i64, i32, i32, i32],
  [i64]), ("kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool]),
  ("kissat_congruence_emit_xor4", [i64, i64, i32, i32, i32, i32], [i64]),
  ("kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64]),
  ("kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64]),
  ("kissat_congruence_count_binaries", [i64], []), ("kissat_congruence_match_binary", [i64, i32,
  i32, i32], [.bool]), ("kissat_congruence_sift_lex_pairs", [i64, i64, i64], []),
  ("kissat_congruence_sort_lex_pairs", [i64, i64], []), ("kissat_congruence_extract_binaries",
  [i64, i64], [i64]), ("kissat_congruence_find_units_equivs", [i64, i64], [i64]),
  ("kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64]),
  ("kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64]), ("kissat_congruence_match_and",
  [i64, i32, i32, .bool], [.bool]), ("kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32]),
  ("kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], []), ("kissat_congruence_eval_gate",
  [i64, i64, i64, i64, i32, i64], [i64]), ("kissat_congruence_worklist_extract", [i64, i64, i64,
  i64], [i64]), ("kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_sift_pairs", [i64, i64, i64], []), ("kissat_congruence_sort_pairs", [i64,
  i64], []), ("kissat_congruence_forward_subsume", [i64, i64], [i64]),
  ("kissat_congruence_u64_sift", [i64, i64, i64], []), ("kissat_congruence_u64_sort", [i64, i64],
  []), ("kissat_congruence_bsearch_u64", [i64, i64, i64, i64], [.bool]),
  ("kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64]),
  ("kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32]),
  ("kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32]), ("kissat_cong_save_clear_bins",
  [i64, i64, i64], [i64]), ("kissat_cong_restore_bins", [i64, i64, i64], []), ("kissat_congruence",
  [i64, i64], [i64]), ("kitten_max_vars", [i64], [i64]), ("kitten_add_ticks", [i64, i64], []),
  ("kitten_init", [i64, i32], []), ("kitten_watch_clause", [i64, i32, i32, i32], []),
  ("kitten_assign", [i64, i32, i32], []), ("kitten_add_clause", [i64, i64, i32], [.bool]),
  ("kitten_move_to_front", [i64, i32], []), ("kitten_backtrack", [i64, i32], []),
  ("kitten_propagate", [i64], [i32]), ("kitten_analyze_clause", [i64, i32, i32], []),
  ("kitten_analyze", [i64, i32], [.bool]), ("kitten_record_inconsistent_cid", [i64, i32], [i32]),
  ("kitten_compute_failing_cid", [i64, i32], [i32]), ("kitten_save_core_to_top", [i64, i32],
  [i32]), ("kitten_solve", [i64, i64], [i64]), ("kitten_flip_literal", [i64, i32], [.bool]),
  ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]), ("kissat_sweep_add_imported_clause", [i64,
  i64, i32], [.bool]), ("kissat_sweep_add_cone", [i64, i32], [i64]),
  ("kissat_sweep_refine_signatures", [i64, i32, i32], []), ("kissat_sweep_randomize_phases", [i64,
  i32], []), ("kissat_sweep_solve", [i64, i32, i64], [i64]), ("kissat_sweep_flip_round", [i64,
  i32], [i32]), ("kissat_sweep_simulate", [i64, i32, i64], [i32]),
  ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32]), ("kissat_sweep_backbone_units",
  [i64, i32, i32, i64], [i64]), ("kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64]),
  ("kissat_sweep_substitute_literal", [i64, i32, i32], [.bool]),
  ("kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64]), ("kissat_sweep_variable",
  [i64, i32, i64], [i64]), ("kissat_sweep_candidate_sift", [i64, i64, i32, i32], []),
  ("kissat_sweep_schedule_inner", [i64, i32], []), ("kissat_sweep_schedule_outer", [i64, i32], []),
  ("kissat_sweep_next_scheduled", [i64], [i32]), ("kissat_sweep_collect_candidates", [i64], [i32]),
  ("kissat_sweep_variables", [i64, i64, i64], [i64]), ("kissat_sweep", [i64, i64, i64], [i64]),
  ("kissat_remove_duplicated_binaries", [i64], [.bool]), ("kissat_forward_flush_large", [i64], []),
  ("kissat_forward_dense_roundtrip", [i64], []), ("kissat_forward_reconnect_irredundant", [i64],
  []), ("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]),
  ("kissat_forward_check_clause", [i64, i32], [.bool]), ("kissat_forward_connect_subsumer", [i64,
  i32], []), ("kissat_forward_collect_and_sort", [i64], [i64]),
  ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
  ("kissat_find_equivalence_gate_fallback", [i64, i32, i32], [.bool]),
  ("kissat_find_and_gate_fallback", [i64, i32, i32, i32], [.bool]), ("kissat_get_ternary_clause",
  [i64, i32, i32, i32], [.bool]), ("kissat_match_ternary_clause_fallback", [i64, i32, i32, i32,
  i32, i32], [i32]), ("kissat_find_ite_gate_side_fallback", [i64, i32, i32, i32, .bool], [.bool]),
  ("kissat_find_if_then_else_gate_fallback", [i64, i32, i32, i32], [.bool]),
  ("kissat_xor_gate_pattern", [i64, i32, i32, i32], [i32]), ("kissat_find_xor_gate", [i64, i32,
  i32, i32], [.bool]), ("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
  ("kissat_find_equivalence_gate", [i64, i32, i32], [.bool]), ("kissat_eliminate_variable_score",
  [i64, i32], [i64]), ("kissat_elim_heap_up", [i64, i64, i32], []), ("kissat_elim_heap_down", [i64,
  i64, i32], []), ("kissat_elim_heap_push", [i64, i64, i32], [i64]), ("kissat_bve_elim_clause",
  [i64, i32, i32], []), ("kissat_find_and_gate", [i64, i32, i32, i32], [.bool]),
  ("kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool]), ("kissat_match_ternary_clause",
  [i64, i32, i32, i32, i32, i32], [i32]), ("kissat_find_ite_gate_side", [i64, i32, i32, i32,
  .bool], [.bool]), ("kissat_find_if_then_else_gate", [i64, i32, i32, i32], [.bool]),
  ("kissat_def_kitten_watch_fallback", [i64, i32, i32, i32, i32], []),
  ("kissat_def_kitten_assign_fallback", [i64, i32, i32], []), ("kissat_def_kitten_mtf_fallback",
  [i64, i32], []), ("kissat_def_kitten_backtrack_fallback", [i64, i32], []),
  ("kissat_def_kitten_propagate_fallback", [i64], [i32]),
  ("kissat_def_kitten_analyze_clause_fallback", [i64, i32, i32], []),
  ("kissat_def_kitten_analyze_fallback", [i64, i32], [.bool]), ("kissat_def_kitten_solve_fallback",
  [i64, i64, i32], [i64]), ("kissat_def_kitten_core_fallback", [i64], []),
  ("kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool]),
  ("kissat_find_definition_fallback", [i64, i32, i32, i32], []), ("kissat_find_gates_fallback",
  [i64, i32, i32, i32], []), ("kissat_def_kitten_max_vars", [i64], [i64]),
  ("kissat_def_kitten_add_ticks", [i64, i64], []), ("kissat_def_kitten_watch", [i64, i32, i32, i32,
  i32], []), ("kissat_def_kitten_assign", [i64, i32, i32], []), ("kissat_def_kitten_mtf", [i64,
  i32], []), ("kissat_def_kitten_backtrack", [i64, i32], []), ("kissat_def_kitten_propagate",
  [i64], [i32]), ("kissat_def_kitten_analyze_clause", [i64, i32, i32], []),
  ("kissat_def_kitten_analyze", [i64, i32], [.bool]), ("kissat_def_kitten_solve", [i64, i32],
  [i64]), ("kissat_def_kitten_core", [i64], []), ("kissat_def_pick_random", [i64, i32], [i32]),
  ("kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool]),
  ("kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64]),
  ("kissat_find_definition_dir", [i64, i32, i32, i32, .bool], []), ("kissat_find_definition", [i64,
  i32, i32, i32], []), ("kissat_find_gates_dir", [i64, i32, i32, i32, .bool], []),
  ("kissat_find_gates", [i64, i32, i32, i32], []), ("kissat_elim_heap_update", [i64, i64, i32],
  []), ("kissat_generate_resolvent_pair_lit", [i64, i32, i32, i32], [i32]),
  ("kissat_generate_resolvent_pair", [i64, i32, i32, i32], [.bool]),
  ("kissat_bve_flush_units_while_connected", [i64, .bool], [.bool]),
  ("kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32]), ("kissat_bve_weaken_clauses",
  [i64, i32, i32, i32], [.bool]), ("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]),
  ("kissat_bve_extend_need", [i64, i32, i32], [i64]), ("kissat_bve_weaken_unit", [i64, i32, i32,
  i32], [.bool]), ("kissat_eliminate_variable", [i64, i32], [i64]), ("kissat_elim_heap_pop", [i64,
  i64], [i32]), ("kissat_elim_collect_neighbors", [i64, i32], [i64]),
  ("kissat_eliminate_variables", [i64, i64], [i64]), ("kissat_has_elim_candidates", [i64],
  [.bool]), ("kissat_eliminate", [i64, .bool], [i64]), ("kissat_factor_steps_cap", [i64], [i32]),
  ("kissat_factor_clause_lines", [i64], [i64]), ("kissat_factor_heap_up", [i64, i64, i64, i32],
  []), ("kissat_factor_heap_down", [i64, i64, i64, i32, i32], []),
  ("kissat_factor_count_literal_degree", [i64, i32], [i32]), ("kissat_factor_connect_clauses",
  [i64], []), ("kissat_factor_match_large", [i64, i32, i32, i32], [.bool]),
  ("kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32]), ("kissat_factor_pick_candidate",
  [i64, i32, i32], [i32]), ("kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32]),
  ("kissat_factor_commit", [i64, i32], [.bool]), ("kissat_factor_try_literal", [i64, i32, i64],
  [.bool]), ("kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32]),
  ("kissat_factor", [i64, i64], [i64]), ("kissat_has_factor_candidates", [i64], [.bool]),
  ("kissat_reorder_sift", [i64, i64, i64], []), ("kissat_reorder_impl", [i64], [i64]),
  ("kissat_reorder", [i64, i64], [i64]), ("kissat_probe_delta_ticks", [i64, .bool], [i64]),
  ("kissat_probe", [i64, .bool], [i64]), ("kissat_walk_enter_dense", [i64], []),
  ("kissat_walk_fit_cbval", [i64, i64, i64], [i64]), ("kissat_walk_effort", [i64, i64], [i64]),
  ("kissat_walk_init_values", [i64], []), ("kissat_walk_collect_clauses", [i64], [i64]),
  ("kissat_walk_connect_occurrences", [i64, i64], [i64]), ("kissat_walk_break_value", [i64, i32,
  i64], [i32]), ("kissat_walk_pick_literal", [i64, i32, i64], [i64]), ("kissat_walk_flip_literal",
  [i64, i32, i64, i64], [i64]), ("kissat_walk_save_minimum", [i64, i64, .bool], []),
  ("kissat_walk_run", [i64], []), ("kissat_warmup", [i64], []), ("kissat_walk", [i64], []),
  ("kissat_rephase", [i64], []), ("kissat_preprocess", [i64], [i64]), ("kissat_simplify", [i64,
  .bool, .bool], [i64]), ("kissat_search", [i64], [i64]), ("kissat_solve_bytes_seeded", [i64, i64,
  i64, i64, i64, i64], [i64]), ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64])]

private abbrev pfx_0 : List Fn := Src.Float64.fns
private abbrev pfx_1 : List Fn := pfx_0 ++ Src.Dimacs.fns
private abbrev pfx_2 : List Fn := pfx_1 ++ Src.Limits.fns
private abbrev pfx_3 : List Fn := pfx_2 ++ Src.Arena.fns
private abbrev pfx_4 : List Fn := pfx_3 ++ Src.Watch.fns
private abbrev pfx_5 : List Fn := pfx_4 ++ Src.Heap.fns
private abbrev pfx_6 : List Fn := pfx_5 ++ Src.Backtrack.fns
private abbrev pfx_7 : List Fn := pfx_6 ++ Src.Clause.fns
private abbrev pfx_8 : List Fn := pfx_7 ++ Src.Tiers.fns
private abbrev pfx_9 : List Fn := pfx_8 ++ Src.Bump.fns
private abbrev pfx_10 : List Fn := pfx_9 ++ Src.Internal.fns
private abbrev pfx_11 : List Fn := pfx_10 ++ Src.PropSearch.fns
private abbrev pfx_12 : List Fn := pfx_11 ++ Src.Parse.fns
private abbrev pfx_13 : List Fn := pfx_12 ++ Src.Collect.fns
private abbrev pfx_14 : List Fn := pfx_13 ++ Src.Compact.fns
private abbrev pfx_15 : List Fn := pfx_14 ++ Src.Reduce.fns
private abbrev pfx_16 : List Fn := pfx_15 ++ Src.Deduce.fns
private abbrev pfx_17 : List Fn := pfx_16 ++ Src.Minimize.fns
private abbrev pfx_18 : List Fn := pfx_17 ++ Src.Learn.fns
private abbrev pfx_19 : List Fn := pfx_18 ++ Src.Analyze.fns
private abbrev pfx_20 : List Fn := pfx_19 ++ Src.Decide.fns
private abbrev pfx_21 : List Fn := pfx_20 ++ Src.Restart.fns
private abbrev pfx_22 : List Fn := pfx_21 ++ Src.Extend.fns
private abbrev pfx_23 : List Fn := pfx_22 ++ Src.Lucky.fns
private abbrev pfx_24 : List Fn := pfx_23 ++ Src.Vivify.fns
private abbrev pfx_25 : List Fn := pfx_24 ++ Src.Backbone.fns
private abbrev pfx_26 : List Fn := pfx_25 ++ Src.Transitive.fns
private abbrev pfx_27 : List Fn := pfx_26 ++ Src.Substitute.fns
private abbrev pfx_28 : List Fn := pfx_27 ++ Src.Dense.fns
private abbrev pfx_29 : List Fn := pfx_28 ++ Src.Congruence.fns
private abbrev pfx_30 : List Fn := pfx_29 ++ Src.Kitten.fns
private abbrev pfx_31 : List Fn := pfx_30 ++ Src.Sweep.fns
private abbrev pfx_32 : List Fn := pfx_31 ++ Src.Forward.fns
private abbrev pfx_33 : List Fn := pfx_32 ++ Src.Gates.fns
private abbrev pfx_34 : List Fn := pfx_33 ++ Src.Definition.fns
private abbrev pfx_35 : List Fn := pfx_34 ++ Src.Eliminate.fns
private abbrev pfx_36 : List Fn := pfx_35 ++ Src.Factor.fns
private abbrev pfx_37 : List Fn := pfx_36 ++ Src.Reorder.fns
private abbrev pfx_38 : List Fn := pfx_37 ++ Src.Probe.fns
private abbrev pfx_39 : List Fn := pfx_38 ++ Src.Walk.fns
private abbrev pfx_40 : List Fn := pfx_39 ++ Src.Search.fns

private theorem kissatFns_self : ∀ f ∈ pfx_40, f ∈ kissatModule.fns :=
  fun _ hf => hf

theorem mem_of_Search : ∀ f ∈ Src.Search.fns, f ∈ kissatModule.fns := sub_r kissatFns_self
private theorem prefix_39 : ∀ f ∈ pfx_39, f ∈ kissatModule.fns := sub_l kissatFns_self
theorem mem_of_Walk : ∀ f ∈ Src.Walk.fns, f ∈ kissatModule.fns := sub_r prefix_39
private theorem prefix_38 : ∀ f ∈ pfx_38, f ∈ kissatModule.fns := sub_l prefix_39
theorem mem_of_Probe : ∀ f ∈ Src.Probe.fns, f ∈ kissatModule.fns := sub_r prefix_38
private theorem prefix_37 : ∀ f ∈ pfx_37, f ∈ kissatModule.fns := sub_l prefix_38
theorem mem_of_Reorder : ∀ f ∈ Src.Reorder.fns, f ∈ kissatModule.fns := sub_r prefix_37
private theorem prefix_36 : ∀ f ∈ pfx_36, f ∈ kissatModule.fns := sub_l prefix_37
theorem mem_of_Factor : ∀ f ∈ Src.Factor.fns, f ∈ kissatModule.fns := sub_r prefix_36
private theorem prefix_35 : ∀ f ∈ pfx_35, f ∈ kissatModule.fns := sub_l prefix_36
theorem mem_of_Eliminate : ∀ f ∈ Src.Eliminate.fns, f ∈ kissatModule.fns := sub_r prefix_35
private theorem prefix_34 : ∀ f ∈ pfx_34, f ∈ kissatModule.fns := sub_l prefix_35
theorem mem_of_Definition : ∀ f ∈ Src.Definition.fns, f ∈ kissatModule.fns := sub_r prefix_34
private theorem prefix_33 : ∀ f ∈ pfx_33, f ∈ kissatModule.fns := sub_l prefix_34
theorem mem_of_Gates : ∀ f ∈ Src.Gates.fns, f ∈ kissatModule.fns := sub_r prefix_33
private theorem prefix_32 : ∀ f ∈ pfx_32, f ∈ kissatModule.fns := sub_l prefix_33
theorem mem_of_Forward : ∀ f ∈ Src.Forward.fns, f ∈ kissatModule.fns := sub_r prefix_32
private theorem prefix_31 : ∀ f ∈ pfx_31, f ∈ kissatModule.fns := sub_l prefix_32
theorem mem_of_Sweep : ∀ f ∈ Src.Sweep.fns, f ∈ kissatModule.fns := sub_r prefix_31
private theorem prefix_30 : ∀ f ∈ pfx_30, f ∈ kissatModule.fns := sub_l prefix_31
theorem mem_of_Kitten : ∀ f ∈ Src.Kitten.fns, f ∈ kissatModule.fns := sub_r prefix_30
private theorem prefix_29 : ∀ f ∈ pfx_29, f ∈ kissatModule.fns := sub_l prefix_30
theorem mem_of_Congruence : ∀ f ∈ Src.Congruence.fns, f ∈ kissatModule.fns := sub_r prefix_29
private theorem prefix_28 : ∀ f ∈ pfx_28, f ∈ kissatModule.fns := sub_l prefix_29
theorem mem_of_Dense : ∀ f ∈ Src.Dense.fns, f ∈ kissatModule.fns := sub_r prefix_28
private theorem prefix_27 : ∀ f ∈ pfx_27, f ∈ kissatModule.fns := sub_l prefix_28
theorem mem_of_Substitute : ∀ f ∈ Src.Substitute.fns, f ∈ kissatModule.fns := sub_r prefix_27
private theorem prefix_26 : ∀ f ∈ pfx_26, f ∈ kissatModule.fns := sub_l prefix_27
theorem mem_of_Transitive : ∀ f ∈ Src.Transitive.fns, f ∈ kissatModule.fns := sub_r prefix_26
private theorem prefix_25 : ∀ f ∈ pfx_25, f ∈ kissatModule.fns := sub_l prefix_26
theorem mem_of_Backbone : ∀ f ∈ Src.Backbone.fns, f ∈ kissatModule.fns := sub_r prefix_25
private theorem prefix_24 : ∀ f ∈ pfx_24, f ∈ kissatModule.fns := sub_l prefix_25
theorem mem_of_Vivify : ∀ f ∈ Src.Vivify.fns, f ∈ kissatModule.fns := sub_r prefix_24
private theorem prefix_23 : ∀ f ∈ pfx_23, f ∈ kissatModule.fns := sub_l prefix_24
theorem mem_of_Lucky : ∀ f ∈ Src.Lucky.fns, f ∈ kissatModule.fns := sub_r prefix_23
private theorem prefix_22 : ∀ f ∈ pfx_22, f ∈ kissatModule.fns := sub_l prefix_23
theorem mem_of_Extend : ∀ f ∈ Src.Extend.fns, f ∈ kissatModule.fns := sub_r prefix_22
private theorem prefix_21 : ∀ f ∈ pfx_21, f ∈ kissatModule.fns := sub_l prefix_22
theorem mem_of_Restart : ∀ f ∈ Src.Restart.fns, f ∈ kissatModule.fns := sub_r prefix_21
private theorem prefix_20 : ∀ f ∈ pfx_20, f ∈ kissatModule.fns := sub_l prefix_21
theorem mem_of_Decide : ∀ f ∈ Src.Decide.fns, f ∈ kissatModule.fns := sub_r prefix_20
private theorem prefix_19 : ∀ f ∈ pfx_19, f ∈ kissatModule.fns := sub_l prefix_20
theorem mem_of_Analyze : ∀ f ∈ Src.Analyze.fns, f ∈ kissatModule.fns := sub_r prefix_19
private theorem prefix_18 : ∀ f ∈ pfx_18, f ∈ kissatModule.fns := sub_l prefix_19
theorem mem_of_Learn : ∀ f ∈ Src.Learn.fns, f ∈ kissatModule.fns := sub_r prefix_18
private theorem prefix_17 : ∀ f ∈ pfx_17, f ∈ kissatModule.fns := sub_l prefix_18
theorem mem_of_Minimize : ∀ f ∈ Src.Minimize.fns, f ∈ kissatModule.fns := sub_r prefix_17
private theorem prefix_16 : ∀ f ∈ pfx_16, f ∈ kissatModule.fns := sub_l prefix_17
theorem mem_of_Deduce : ∀ f ∈ Src.Deduce.fns, f ∈ kissatModule.fns := sub_r prefix_16
private theorem prefix_15 : ∀ f ∈ pfx_15, f ∈ kissatModule.fns := sub_l prefix_16
theorem mem_of_Reduce : ∀ f ∈ Src.Reduce.fns, f ∈ kissatModule.fns := sub_r prefix_15
private theorem prefix_14 : ∀ f ∈ pfx_14, f ∈ kissatModule.fns := sub_l prefix_15
theorem mem_of_Compact : ∀ f ∈ Src.Compact.fns, f ∈ kissatModule.fns := sub_r prefix_14
private theorem prefix_13 : ∀ f ∈ pfx_13, f ∈ kissatModule.fns := sub_l prefix_14
theorem mem_of_Collect : ∀ f ∈ Src.Collect.fns, f ∈ kissatModule.fns := sub_r prefix_13
private theorem prefix_12 : ∀ f ∈ pfx_12, f ∈ kissatModule.fns := sub_l prefix_13
theorem mem_of_Parse : ∀ f ∈ Src.Parse.fns, f ∈ kissatModule.fns := sub_r prefix_12
private theorem prefix_11 : ∀ f ∈ pfx_11, f ∈ kissatModule.fns := sub_l prefix_12
theorem mem_of_PropSearch : ∀ f ∈ Src.PropSearch.fns, f ∈ kissatModule.fns := sub_r prefix_11
private theorem prefix_10 : ∀ f ∈ pfx_10, f ∈ kissatModule.fns := sub_l prefix_11
theorem mem_of_Internal : ∀ f ∈ Src.Internal.fns, f ∈ kissatModule.fns := sub_r prefix_10
private theorem prefix_9 : ∀ f ∈ pfx_9, f ∈ kissatModule.fns := sub_l prefix_10
theorem mem_of_Bump : ∀ f ∈ Src.Bump.fns, f ∈ kissatModule.fns := sub_r prefix_9
private theorem prefix_8 : ∀ f ∈ pfx_8, f ∈ kissatModule.fns := sub_l prefix_9
theorem mem_of_Tiers : ∀ f ∈ Src.Tiers.fns, f ∈ kissatModule.fns := sub_r prefix_8
private theorem prefix_7 : ∀ f ∈ pfx_7, f ∈ kissatModule.fns := sub_l prefix_8
theorem mem_of_Clause : ∀ f ∈ Src.Clause.fns, f ∈ kissatModule.fns := sub_r prefix_7
private theorem prefix_6 : ∀ f ∈ pfx_6, f ∈ kissatModule.fns := sub_l prefix_7
theorem mem_of_Backtrack : ∀ f ∈ Src.Backtrack.fns, f ∈ kissatModule.fns := sub_r prefix_6
private theorem prefix_5 : ∀ f ∈ pfx_5, f ∈ kissatModule.fns := sub_l prefix_6
theorem mem_of_Heap : ∀ f ∈ Src.Heap.fns, f ∈ kissatModule.fns := sub_r prefix_5
private theorem prefix_4 : ∀ f ∈ pfx_4, f ∈ kissatModule.fns := sub_l prefix_5
theorem mem_of_Watch : ∀ f ∈ Src.Watch.fns, f ∈ kissatModule.fns := sub_r prefix_4
private theorem prefix_3 : ∀ f ∈ pfx_3, f ∈ kissatModule.fns := sub_l prefix_4
theorem mem_of_Arena : ∀ f ∈ Src.Arena.fns, f ∈ kissatModule.fns := sub_r prefix_3
private theorem prefix_2 : ∀ f ∈ pfx_2, f ∈ kissatModule.fns := sub_l prefix_3
theorem mem_of_Limits : ∀ f ∈ Src.Limits.fns, f ∈ kissatModule.fns := sub_r prefix_2
private theorem prefix_1 : ∀ f ∈ pfx_1, f ∈ kissatModule.fns := sub_l prefix_2
theorem mem_of_Dimacs : ∀ f ∈ Src.Dimacs.fns, f ∈ kissatModule.fns := sub_r prefix_1
private theorem prefix_0 : ∀ f ∈ pfx_0, f ∈ kissatModule.fns := sub_l prefix_1
theorem mem_of_Float64 : ∀ f ∈ Src.Float64.fns, f ∈ kissatModule.fns := prefix_0

/-- Certify one `UTblOkAt` leaf from `xs[localIdx]? = some fn` and a kernel `compileU` check. -/
theorem utbl_leaf_of_src {xs : List Fn} {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hsub : ∀ f ∈ xs, f ∈ kissatModule.fns)
    (hget : xs[localIdx]? = some fn)
    (hsig : kissatSigs[fnId]? = some fn.sig)
    (hcomp : compileU kissatSigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt kissatModule kissatSigs 0 fnId (.leaf uf) :=
  utbl_leaf_of_sub (fun _ h => h) kissatModule_wf hsub hget hsig hcomp

end

end LeanQbe.T.Examples.Kissat.NvCdcl
