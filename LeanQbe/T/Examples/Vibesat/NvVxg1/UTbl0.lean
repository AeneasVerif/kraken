/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.UFlat
public import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.FlatLemmas

/-!
# Vibesat `NvVxg1` `UTbl` Certificates (Part 0)

Signature table `vibesatSigs` (`438` entries for `vibesatHostModule`) and
kernel-checked `compileU` + `UTblOkAt` leaf certificates for `26` leaves.
-/

set_option autoImplicit false
namespace LeanQbe.T.Examples.Vibesat.NvVxg1
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.Examples.Vibesat.Src.Full

public section

@[expose] noncomputable def vibesatSigs0 : List SigEntry :=
  [("f64u_msb64", [i64], [i64]), ("f64u_round_pack", [i64, i64], [i64]), ("f64u_add_slow", [i64,
  i64], [i64]), ("f64u_add", [i64, i64], [i64]), ("f64u_sub", [i64, i64], [i64]), ("f64u_mul",
  [i64, i64], [i64]), ("f64u_div", [i64, i64], [i64]), ("f64u_inv_u64", [i64], [i64]),
  ("f64u_from_u64", [i64], [i64]), ("f64u_to_u64", [i64], [i64]), ("u64_mul128", [i64, i64], [i64,
  i64]), ("f64s_add", [i64, i64], [i64]), ("f64u_log10_u64", [i64], [i64]), ("kissat_nlogpown",
  [i64, i64], [i64]), ("kissat_get_watermark4", [i64], [i64]), ("kissat_set_watermark4", [i64,
  i64], []), ("kissat_is_ws", [i64], [.bool]), ("kissat_is_digit", [i64], [.bool]),
  ("kissat_skip_ws_comments", [i64, i64], [i64]), ("kissat_skip_ws1", [i64, i64], [.bool]),
  ("kissat_read_nat", [i64, i64], [.bool]), ("kissat_parse_header", [i64, i64, i64], [.bool]),
  ("kissat_next_lit", [i64, i64], [i64]), ("kissat_check_model", [i64, i64, i64, i64, i64],
  [i64]), ("kissat_skip_clause", [i64, i64], [.bool]), ("kissat_isqrt", [i64], [i64]),
  ("kissat_ilog10", [i64], [i64]), ("kissat_tick_reluctant", [i64], []),
  ("kissat_scale_delta_probe", [i64, i64], [i64]), ("kissat_update_smooth", [i64, i64], []),
  ("kissat_scale_delta", [i64, i64], [i64]), ("kissat_fill_u64", [i64, i64, i64], []),
  ("kissat_sort_u32", [i64, i32], []), ("kissat_max_u64", [i64, i64], [i64]),
  ("kissat_elim_delta_ticks", [i64, .bool], [i64]), ("kissat_lcg_next", [i64], [i64]),
  ("kissat_ext_get64", [i64, i64], [i64]), ("kissat_ext_set64", [i64, i64, i64], []),
  ("kissat_dec_clause_count", [i64, i32], []), ("kissat_mark_added_literal", [i64, i32], []),
  ("kissat_mode_state_init", [i64], []), ("kissat_swap_averages", [i64, i64, i64], []),
  ("kissat_arena_next", [i64, i32], [i32]), ("kissat_allocate_clause", [i64, i32, i32, .bool],
  [i64]), ("kissat_vector_sift", [i64, i64, i64, i64], []), ("kissat_vector_radix_sort", [i64,
  i64, i64, i64, i64, i64], []), ("kissat_defrag_vectors_impl", [i64], []),
  ("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]), ("kissat_push_watch_impl", [i64,
  i32, i32, i32, i32], [.bool]), ("kissat_defrag_vectors", [i64], []), ("kissat_push_watch", [i64,
  i32, i32, i32, i32], [.bool]), ("kissat_pop_watch", [i64, i32, i32], []),
  ("kissat_unwatch_large", [i64, i32, i32], []), ("kissat_has_binary", [i64, i32, i32], [.bool]),
  ("kissat_remove_binary_watch", [i64, i32, i32], []), ("kissat_delete_binary", [i64, i32, i32],
  []), ("kissat_prioritize_binaries", [i64], [.bool]), ("kissat_sort_binary_watches", [i64], []),
  ("kissat_has_ternary", [i64, i32, i32, i32], [.bool]), ("kissat_factor_unwatch_large", [i64,
  i32, i32], []), ("kissat_factor_flush_large", [i64], []), ("kissat_bubble_up", [i64, i32], []),
  ("kissat_bubble_down", [i64, i32], []), ("kissat_push_heap", [i64, i32], []),
  ("kissat_pop_heap", [i64], [i64]), ("kissat_deactivate_variable", [i64, i32, i32], []),
  ("kissat_assign_at_level", [i64, i32, i32, i32], []), ("kissat_assign", [i64, i32, i32], []),
  ("kissat_update_target_and_best_phases", [i64], []),
  ("kissat_backtrack_without_updating_phases", [i64, i64], []), ("kissat_backtrack", [i64, i64],
  []), ("kissat_backtrack_after_conflict", [i64, i64], []), ("kissat_new_clause", [i64, i32, i32,
  .bool], [i64]), ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
  ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]), ("kissat_new_binary_clause", [i64,
  i32, i32], [i64]), ("kissat_assign_unit", [i64, i32], [.bool]), ("kissat_tiers_init", [i64],
  []), ("kissat_tiers_ensure_init", [i64], []), ("kissat_add_ticks", [i64, i64], []),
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
  ("kissat_init_arenas", [i64, i64, i64, i64], []), ("kissat_init_state_impl", [i64, i64, i64,
  i64, i64], [.bool]), ("kissat_init_state", [i64, i64, i64, i64, i64], [.bool]),
  ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]), ("kissat_init_fresh_variable",
  [i64, i32], []), ("kissat_classify", [i64], []), ("kissat_propagate_watch_overflow", [i64, i32,
  i32, i32], [.bool]), ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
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
  ("kissat_compact_assign_map", [i64], [i64]), ("kissat_compact_record_extend", [i64, i64, i64],
  [.bool]), ("kissat_compact_binaries", [i64, i64, i64], []), ("kissat_compact_arena", [i64, i64],
  [i64]), ("kissat_compact_variables", [i64, i64, i64], []), ("kissat_compact_queue_sift", [i64,
  i64, i64, i64], []), ("kissat_compact_queue", [i64, i64], []), ("kissat_compact_heap", [i64,
  i64], []), ("kissat_compact", [i64], [i64]), ("kissat_reducible_less", [i64, i32, i32],
  [.bool]), ("kissat_reducible_sift", [i64, i64, i64, i64], []), ("kissat_sort_reducibles", [i64,
  i64], []), ("kissat_reduce", [i64, .bool], [i64]), ("kissat_reduce_purge", [i64], [i64]),
  ("kissat_analyze_literal", [i64, i32, i32], [.bool]), ("kissat_analyze_reason", [i64, i32, i32],
  [.bool]), ("kissat_reset_analyzed", [i64], []), ("kissat_large_on_the_fly_strengthen", [i64,
  i32, i32], [.bool]), ("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool]),
  ("kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], []),
  ("kissat_deduce_first_uip_clause", [i64], [i64]), ("kissat_minimize_mark", [i64, i32, i8], []),
  ("kissat_sort_deduced_clause", [i64], []), ("kissat_minimize_literal", [i64, i32, .bool, .bool],
  [.bool]), ("kissat_shrink_lower_literal", [i64, i32, i32], [.bool]), ("kissat_shrink_block",
  [i64, i64, i64, i32, i64], [.bool]), ("kissat_shrink_and_minimize_impl", [i64], [i64]),
  ("kissat_determine_new_level", [i64, i64], [i64]), ("kissat_one_literal_on_conflict_level",
  [i64], [i64]), ("kissat_eagerly_subsume_last_learned", [i64, i64], []), ("kissat_learn_clause",
  [i64, i64], [i64]), ("kissat_analyze_failed_literal", [i64], [i64]),
  ("kissat_restore_bump_analyzed_mode", [i64, .bool], []), ("kissat_analyze_reason_side_literals",
  [i64], []), ("kissat_analyze_core", [i64], [i64]), ("kissat_analyze", [i64], [i64]),
  ("kissat_next_decision_variable", [i64], [i64]), ("kissat_next_random_decision_level", [i64,
  i64], [i64]), ("kissat_next_random_decision", [i64], [i64]), ("kissat_decide_core", [i64],
  [i64]), ("kissat_decide", [i64], [i64]), ("kissat_restarting", [i64], [i64]), ("kissat_restart",
  [i64], []), ("kissat_switch_search_mode", [i64], []), ("kissat_weaken_binary", [i64, i32, i32],
  [.bool]), ("kissat_weaken_clause", [i64, i32, i32], [.bool]), ("kissat_extend_stack", [i64],
  []), ("kissat_unpermute_model", [i64], []), ("kissat_extend", [i64], []), ("kissat_lucky_order",
  [i64], [i64]), ("kissat_lucky_scan", [i64, .bool, .bool], [i64]), ("kissat_lucky_polar", [i64],
  [i64]), ("kissat_lucky", [i64], [i64]), ("kissat_vivify_unreason", [i64, i32], []),
  ("kissat_vivify_best_watch_slice", [i64, i64, i32, i32], []), ("kissat_vivify_simplify", [i64,
  i32], [i64]), ("kissat_vivify_commit", [i64, i32, i32, i32], [i64]),
  ("kissat_vivify_mark_garbage", [i64, i32], []), ("kissat_vivify_subsumes_binary", [i64, i32,
  i32], [.bool]), ("kissat_vivify_subsumes_clause", [i64, i32, .bool], [.bool]),
  ("kissat_recompute_and_promote", [i64, i32], []), ("kissat_vivify_deduce", [i64, i32, i32, i32],
  [i32]), ("kissat_vivify_best_implied", [i64, i32], [i32]), ("kissat_vivify_reestablish", [i64,
  i32], []), ("kissat_vivify_instantiate", [i64, i32, i32], [i64])]

@[expose] noncomputable def vibesatSigs1 : List SigEntry :=
  [("kissat_vivify_finish", [i64, i32, i32, .bool, i32, .bool], [i64]),
  ("kissat_vivify_sift_counts", [i64, i64, i64], []), ("kissat_vivify_sort_by_counts", [i64, i32],
  []), ("kissat_vivify_clause", [i64, i32], [i64]), ("kissat_vivify_tier_match", [i64, i32, i64],
  [.bool]), ("kissat_vivify_collect", [i64, i64], [i64]), ("kissat_vivify_sort_sift", [i64, i64,
  i64], []), ("kissat_vivify_sort_schedule", [i64, i64], []), ("kissat_vivify_tier", [i64, i64,
  i64, i64], [i64]), ("kissat_vivify", [i64], [i64]), ("kissat_schedule_backbone_candidates",
  [i64], [i64]), ("kissat_keep_backbone_candidates", [i64, i64], []),
  ("kissat_backbone_backtrack", [i64, i64, i64], []), ("kissat_backbone_propagate", [i64, i64,
  .bool], [.bool]), ("kissat_backbone_analyze", [i64, i32, i32, i64], [i32]),
  ("kissat_backbone_round", [i64, i64, .bool], [i64]), ("kissat_binary_clauses_backbone", [i64,
  i64], [i64]), ("kissat_count_watches", [i64, i32], [i64]), ("kissat_transitive_reduce_literal",
  [i64, i32, .bool], [.bool]), ("kissat_transitive_less", [i64, i32, i32], [.bool]),
  ("kissat_transitive_sort_candidates", [i64, i64], []), ("kissat_transitive_reduction", [i64,
  i64], [i64]), ("kissat_tarjan_pop_scc", [i64, i32, i32, i32], [.bool]),
  ("kissat_determine_representatives", [i64], [i64]), ("kissat_substitute_eliminate_vars", [i64,
  i64], [.bool]), ("kissat_substitute_binaries", [i64], [.bool]), ("kissat_substitute_clauses",
  [i64], [.bool]), ("kissat_substitute", [i64], [i64]), ("kissat_count_occurrences", [i64, i32,
  i64], [i64]), ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
  ("kissat_enter_dense_mode_extended", [i64, .bool], [.bool]), ("kissat_enter_dense_mode_cong",
  [i64], [.bool]), ("kissat_enter_dense_mode", [i64], [.bool]), ("kissat_resume_sparse_nosort",
  [i64], [i64]), ("kissat_resume_sparse_mode", [i64], [i64]), ("kissat_dense_propagate_literal",
  [i64, i32], [.bool]), ("kissat_dense_propagate", [i64], [.bool]), ("kissat_dense_flush_units",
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
  ("kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool]),
  ("kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32]), ("kissat_congruence_ht_remove",
  [i64, i64, i64, i64, i64], []), ("kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64],
  [i64]), ("kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_sift_pairs", [i64, i64, i64], []), ("kissat_congruence_sort_pairs", [i64,
  i64], []), ("kissat_congruence_forward_subsume", [i64, i64], [i64]),
  ("kissat_congruence_u64_sift", [i64, i64, i64], []), ("kissat_congruence_u64_sort", [i64, i64],
  []), ("kissat_congruence_bsearch_u64", [i64, i64, i64, i64], [.bool]),
  ("kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64]),
  ("kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64]),
  ("kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32]),
  ("kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32]), ("kissat_cong_save_clear_bins",
  [i64, i64, i64], [i64]), ("kissat_cong_restore_bins", [i64, i64, i64], []),
  ("kissat_congruence", [i64, i64], [i64]), ("kitten_max_vars", [i64], [i64]),
  ("kitten_add_ticks", [i64, i64], []), ("kitten_init", [i64, i32], []), ("kitten_watch_clause",
  [i64, i32, i32, i32], []), ("kitten_assign", [i64, i32, i32], []), ("kitten_add_clause", [i64,
  i64, i32], [.bool]), ("kitten_move_to_front", [i64, i32], []), ("kitten_backtrack", [i64, i32],
  []), ("kitten_propagate", [i64], [i32]), ("kitten_analyze_clause", [i64, i32, i32], []),
  ("kitten_analyze", [i64, i32], [.bool]), ("kitten_record_inconsistent_cid", [i64, i32], [i32]),
  ("kitten_compute_failing_cid", [i64, i32], [i32]), ("kitten_save_core_to_top", [i64, i32],
  [i32]), ("kitten_solve", [i64, i64], [i64]), ("kitten_flip_literal", [i64, i32], [.bool]),
  ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]), ("kissat_sweep_add_imported_clause",
  [i64, i64, i32], [.bool]), ("kissat_sweep_add_cone", [i64, i32], [i64]),
  ("kissat_sweep_refine_signatures", [i64, i32, i32], []), ("kissat_sweep_randomize_phases", [i64,
  i32], []), ("kissat_sweep_solve", [i64, i32, i64], [i64]), ("kissat_sweep_simulate", [i64, i32,
  i64], [i32]), ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32]),
  ("kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64]), ("kissat_sweep_substitute_arena",
  [i64, i32, i32, i32], [i64]), ("kissat_sweep_substitute_literal", [i64, i32, i32], [.bool]),
  ("kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64]), ("kissat_sweep_variable",
  [i64, i32, i64], [i64]), ("kissat_sweep_schedule_inner", [i64, i32], []),
  ("kissat_sweep_schedule_outer", [i64, i32], []), ("kissat_sweep_next_scheduled", [i64], [i32]),
  ("kissat_sweep_collect_candidates", [i64], [i32]), ("kissat_sweep_variables", [i64, i64, i64],
  [i64]), ("kissat_sweep", [i64, i64, i64], [i64]), ("kissat_remove_duplicated_binaries", [i64],
  [.bool]), ("kissat_forward_flush_large", [i64], []), ("kissat_forward_reconnect_irredundant",
  [i64], []), ("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]),
  ("kissat_forward_check_clause", [i64, i32], [.bool]), ("kissat_forward_connect_subsumer", [i64,
  i32], []), ("kissat_forward_collect_and_sort", [i64], [i64]),
  ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
  ("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
  ("kissat_eliminate_variable_score", [i64, i32], [i64]), ("kissat_elim_heap_up", [i64, i64, i32],
  []), ("kissat_elim_heap_down", [i64, i64, i32], []), ("kissat_elim_heap_push", [i64, i64, i32],
  [i64]), ("kissat_bve_elim_clause", [i64, i32, i32], []), ("kissat_find_and_gate", [i64, i32,
  i32, i32], [.bool]), ("kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool]),
  ("kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32]),
  ("kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool]), ("kissat_def_certify_unit",
  [i64, i32, i32, i32, i32, i32], [.bool]), ("kissat_def_kitten_max_vars", [i64], [i64]),
  ("kissat_def_kitten_add_ticks", [i64, i64], []), ("kissat_def_kitten_watch", [i64, i32, i32,
  i32, i32], []), ("kissat_def_kitten_assign", [i64, i32, i32], []), ("kissat_def_kitten_mtf",
  [i64, i32], []), ("kissat_def_kitten_backtrack", [i64, i32], []),
  ("kissat_def_kitten_propagate", [i64], [i32]), ("kissat_def_kitten_analyze_clause", [i64, i32,
  i32], []), ("kissat_def_kitten_analyze", [i64, i32], [.bool]), ("kissat_def_kitten_solve", [i64,
  i32], [i64]), ("kissat_def_kitten_core", [i64], []), ("kissat_def_pick_random", [i64, i32],
  [i32]), ("kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool]),
  ("kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64]),
  ("kissat_find_definition_dir", [i64, i32, i32, i32, .bool], []), ("kissat_find_gates_dir", [i64,
  i32, i32, i32, .bool], []), ("kissat_elim_heap_update", [i64, i64, i32], []),
  ("kissat_generate_resolvent_pair_lit", [i64, i32, i32, i32], [i32]),
  ("kissat_bve_flush_units_while_connected", [i64, .bool], [.bool]),
  ("kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32]), ("kissat_bve_weaken_clauses",
  [i64, i32, i32, i32], [.bool]), ("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]),
  ("kissat_bve_extend_need", [i64, i32, i32], [i64]), ("kissat_bve_weaken_unit", [i64, i32, i32,
  i32], [.bool]), ("kissat_eliminate_variable", [i64, i32], [i64]), ("kissat_elim_heap_pop", [i64,
  i64], [i32]), ("kissat_eliminate_variables", [i64, i64], [i64]), ("kissat_has_elim_candidates",
  [i64], [.bool]), ("kissat_eliminate", [i64, .bool], [i64]), ("kissat_factor_steps_cap", [i64],
  [i32]), ("kissat_factor_clause_lines", [i64], [i64]), ("kissat_factor_heap_up", [i64, i64, i64,
  i32], []), ("kissat_factor_heap_down", [i64, i64, i64, i32, i32], []),
  ("kissat_factor_count_literal_degree", [i64, i32], [i32]), ("kissat_factor_connect_clauses",
  [i64], []), ("kissat_factor_match_large", [i64, i32, i32, i32], [.bool]),
  ("kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32]), ("kissat_factor_pick_candidate",
  [i64, i32, i32], [i32]), ("kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32]),
  ("kissat_factor_commit", [i64, i32], [.bool]), ("kissat_factor_try_literal", [i64, i32, i64],
  [.bool]), ("kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32]),
  ("kissat_factor", [i64, i64], [i64]), ("kissat_reorder_sift", [i64, i64, i64], []),
  ("kissat_reorder_impl", [i64], [i64]), ("kissat_reorder", [i64, i64], [i64]),
  ("kissat_probe_delta_ticks", [i64, .bool], [i64]), ("kissat_probe", [i64, .bool], [i64]),
  ("kissat_walk_enter_dense", [i64], []), ("kissat_walk_fit_cbval", [i64, i64, i64], [i64]),
  ("kissat_walk_effort", [i64, i64], [i64]), ("kissat_walk_init_values", [i64], []),
  ("kissat_walk_collect_clauses", [i64], [i64]), ("kissat_walk_connect_occurrences", [i64, i64],
  [i64]), ("kissat_walk_break_value", [i64, i32, i64], [i32]), ("kissat_walk_pick_literal", [i64,
  i32, i64], [i64]), ("kissat_walk_flip_literal", [i64, i32, i64, i64], [i64]),
  ("kissat_walk_save_minimum", [i64, i64, .bool], []), ("kissat_walk_run", [i64], []),
  ("kissat_warmup", [i64], []), ("kissat_walk", [i64], []), ("kissat_rephase", [i64], []),
  ("vg_rd32", [i64, i64], [i32]), ("vg_wr32", [i64, i64, i32], []), ("vg_rd16", [i64, i64],
  [i32]), ("vg_wr16", [i64, i64, i32], []), ("vg_rd8", [i64, i64], [i32]), ("vg_wr8", [i64, i64,
  i32], []), ("vg_popcnt32", [i32], [i32]), ("vg_expected_mask", [i32, i32], [i32]),
  ("vg_clear_marks", [i64, i64, i64], []), ("vibesat_export_vin1", [i64, i64, i64], [.bool, i32,
  i32]), ("vg_check_base_recs", [i64, i64, i64, i64, i64], [.bool]), ("vg_check_clause_evs", [i64,
  i64, i64, i64], [.bool]), ("vg_check_bin_evs", [i64, i64, i64, i64], [.bool]),
  ("vg_check_deriv_steps", [i64, i64, i64, i64], [i32]), ("vibesat_verify_vxg1", [i64, i64, i64,
  i64, i32], [i32, i64, i32]), ("vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64]),
  ("vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64]), ("vibesat_xorgauss_wasm", [i64, i64],
  [i64]), ("vibesat_card_uf_find", [i64, i32], [i32]), ("vibesat_card_refute", [i64], [i64]),
  ("vibesat_preprocess_m6", [i64, i64], [i64]), ("vibesat_simplify_m6", [i64, .bool, .bool],
  [i64]), ("vibesat_search_m6", [i64], [i64]), ("vibesat_solve_bytes_wasm", [i64, i64, i64, i64,
  i64, i64], [i64]), ("vibesat_solve_bytes", [i64, i64, i64, i64, i64], [i64])]

@[expose] noncomputable def vibesatSigs : List SigEntry := vibesatSigs0 ++ vibesatSigs1

theorem okLeaf_of_get (base : Nat) (uf : UFlat)
    (h : match vibesatHostModule.fns[base]? with
      | none => False
      | some fn => vibesatSigs[base]? = some fn.sig ∧
          compileU vibesatSigs [] (pushTypes fn.as [])
            (reifyFunc fn.body) = some uf) :
    UTblOkAt vibesatHostModule vibesatSigs 0 base (.leaf uf) := by
  cases hget : vibesatHostModule.fns[base]? with
  | none => rw [hget] at h; exact False.elim h
  | some fn =>
    rw [hget] at h
    have hmem : fn ∈ vibesatHostModule.fns := List.mem_of_getElem? hget
    exact .leaf hmem h.1 (vibesatHostModule_wf fn hmem) h.2

@[expose] noncomputable def uf_0 : UFlat :=
  (.group [(.group [(.group [(.group [(.group [(.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64)
  (.var 1) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 1) (.imm 1) (.jump 0 [(.var 0)]))
  (.jump 0 [(.var 1)]))))] (.let1 (.sext .w32 .w64) (.imm 2) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 2)
  (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 2) (.jump 0 [(.var 1),
  (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 4) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 4) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5)
  (.imm 4) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext
  .w32 .w64) (.imm 8) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var
  0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 8) (.let2 (.lshr .w64) (.var 5) (.var 0) (.let2
  (.add .w64) (.var 5) (.imm 8) (.jump 0 [(.var 1), (.var 0)])))) (.jump 0 [(.var 4), (.var
  3)]))))))] (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp
  .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 16) (.let2 (.lshr
  .w64) (.var 5) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 16) (.jump 0 [(.var 1), (.var 0)]))))
  (.jump 0 [(.var 4), (.var 3)]))))))] (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.imm
  1) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 32) (.let2 (.lshr .w64) (.var 4) (.var 0) (.let2 (.add .w64) (.imm 0) (.imm 32) (.jump 0
  [(.var 1), (.var 0)])))) (.jump 0 [(.var 3), (.imm 0)]))))))
theorem okLeaf_0 : UTblOkAt vibesatHostModule vibesatSigs 0 0 (.leaf uf_0) :=
  okLeaf_of_get 0 uf_0 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_1 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group
  [(.let2 (.cmp .uge .w64) (.var 1) (.imm 2047) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 .and (.var 1) (.imm 7) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 3)
  (.var 0) (.group [(.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0)
  (.imm 1) (.let2 .and (.var 5) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var 0)]))))))))]
  (.group [(.let2 (.add .w64) (.var 0) (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])] (.let1
  (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4) (.var
  0) (.let2 (.add .w64) (.var 11) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz
  (.var 0) (.ret [(.imm 9218868437227405312)]) (.jump 0 [(.var 1), (.var 2)])))))) (.jump 0 [(.var
  9), (.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.imm 4) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w64) (.var 3) (.imm 4) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 1) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 9), (.var 4)]))))
  (.jump 1 [(.var 7), (.var 2)]))))))))))))] (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var
  0) (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .ult
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.let2 .and (.var 4) (.imm 7) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.lshr .w64) (.var 6) (.var 0) (.group [(.ret [(.var 0)])] (.group [(.let2 (.add
  .w64) (.var 0) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2 (.cmp .eq .w64) (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.ret [(.var 0)]))) (.jump 1 [(.var 3)]))))))] (.let2 (.cmp
  .ugt .w64) (.var 2) (.imm 4) (.jnz (.var 0) (.jump 0 []) (.let2 (.cmp .eq .w64) (.var 3) (.imm
  4) (.jnz (.var 0) (.let2 .and (.var 2) (.imm 1) (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.jump 0 []) (.jump 1 [(.var 4)])))) (.jump 1 [(.var 2)])))))))))) (.jump 0 [])))))
  (.jump 0 []))))] (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 0 [(.var 4)] (.let2 (.sub .w64) (.var
  0) (.imm 55) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2
  .and (.var 8) (.var 0) (.let2 (.lshr .w64) (.var 9) (.var 3) (.group [(.let2 .or (.var 1) (.var
  0) (.let2 (.add .w64) (.var 13) (.var 6) (.jump 1 [(.var 0), (.var 1)])))] (.let2 (.cmp .ne
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))))))))))
  (.group [(.jump 1 [(.var 1), (.var 0)])] (.let1 (.sext .w32 .w64) (.imm 55) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.cmp .ult .w64) (.var 6) (.var 0) (.jnz (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 8) (.imm 1) (.jnz (.var 0) (.call 0 [(.var 8)] (.let2 (.sub .w64) (.imm 55) (.var 0)
  (.group [(.let2 (.shl .w64) (.var 11) (.var 0) (.let2 (.sub .w64) (.var 13) (.var 1) (.jump 1
  [(.var 0), (.var 1)])))] (.let2 (.sub .w64) (.var 11) (.imm 1) (.let2 (.cmp .ult .w64) (.var 1)
  (.var 0) (.jnz (.var 0) (.jump 0 [(.var 2)]) (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0
  [(.var 0)])))))))) (.jump 0 [(.var 9), (.var 8)]))) (.jump 0 [(.var 8), (.var 7)])))))))))))))
theorem okLeaf_1 : UTblOkAt vibesatHostModule vibesatSigs 0 1 (.leaf uf_1) :=
  okLeaf_of_get 1 uf_1 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_4 : UFlat :=
  (.let2 (.cmp .ule .w64) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.cmp .eq
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.ret [(.var 3)]) (.let1 (.sext .w32 .w64) (.imm 52)
  (.let2 (.lshr .w64) (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.lshr .w64)
  (.var 5) (.var 0) (.let2 (.cmp .uge .w64) (.var 2) (.imm 2047) (.jnz (.var 0) (.ret [(.var 8)])
  (.group [(.group [(.group [(.group [(.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp .ugt .w64)
  (.var 0) (.imm 57) (.jnz (.var 0) (.ret [(.var 14)]) (.group [(.let2 (.sub .w64) (.var 6) (.var
  0) (.let2 (.cmp .eq .w64) (.var 11) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 3)
  (.let2 (.lshr .w64) (.var 2) (.var 0) (.ret [(.var 0)]))) (.let1 (.sext .w32 .w64) (.imm 55)
  (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.lshr .w64) (.var 5) (.var 0) (.group [(.let2 (.add
  .w64) (.var 1) (.var 0) (.group [(.let2 (.lshr .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var
  15) (.var 1) (.let2 (.cmp .uge .w64) (.var 0) (.imm 2047) (.jnz (.var 0) (.ret [(.imm
  9218868437227405312)]) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.var 2) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 7) (.var 0) (.let2 .or (.var 4) (.var 0) (.ret [(.var
  0)]))))))))))))] (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2
  (.cmp .uge .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm
  0)])))))))] (.let2 .and (.var 6) (.imm 7) (.let2 .and (.var 1) (.imm 1) (.let2 (.add .w64) (.var
  1) (.var 0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 4) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump
  0 [(.imm 0)]))))))))) (.call 1 [(.var 9), (.var 4)] (.ret [(.var 0)])))))))))] (.let2 (.cmp .ugt
  .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 2) (.let2 (.sub .w64)
  (.var 0) (.imm 1) (.let2 .and (.var 7) (.var 0) (.let2 (.lshr .w64) (.var 8) (.var 5) (.group
  [(.let2 .or (.var 1) (.var 0) (.jump 1 [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0)
  (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))))))) (.jump 0 [(.var 5)])))))))]
  (.let2 (.cmp .eq .w64) (.var 4) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.var
  5)]))))] (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0
  [(.var 6)]))))] (.let2 (.cmp .eq .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 12) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump
  0 [(.var 0)]))))))) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var
  0) (.imm 1) (.let2 .and (.var 14) (.var 0) (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))] (.let2 (.cmp .eq
  .w64) (.var 3) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64)
  (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 12) (.var 0) (.let1
  (.sext .w32 .w64) (.imm 3) (.let2 (.shl .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))
  (.let1 (.sext .w32 .w64) (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64)
  (.imm 52) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and
  (.var 14) (.var 0) (.let2 .or (.var 4) (.var 0) (.let1 (.sext .w32 .w64) (.imm 3) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.jump 0 [(.var 0)])))))))))))))))))))))))
theorem okLeaf_4 : UTblOkAt vibesatHostModule vibesatSigs 0 4 (.leaf uf_4) :=
  okLeaf_of_get 4 uf_4 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_7 : UFlat :=
  (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 9218868437227405312)])
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 1) (.jnz (.var 0) (.ret [(.imm 4607182418800017408)])
  (.call 0 [(.var 2)] (.let2 (.sub .w64) (.var 3) (.imm 1) (.let2 .and (.var 4) (.var 0) (.let2
  (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .uge .w64) (.var 3) (.imm 1023)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.imm 1023) (.var 4) (.let1 (.sext .w32
  .w64) (.imm 52) (.let2 (.shl .w64) (.var 1) (.var 0) (.ret [(.var 0)])))))) (.group [(.let2
  (.sub .w64) (.imm 1023) (.var 2) (.let2 (.cmp .ule .w64) (.var 1) (.imm 8) (.jnz (.var 0) (.let2
  (.add .w64) (.imm 55) (.var 2) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2D .udiv (.var 0) (.var
  5) (.let2 (.mul .w64) (.var 0) (.var 6) (.let2 (.sub .w64) (.var 2) (.var 0) (.group [(.call 1
  [(.var 7), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0)
  (.let2 .or (.var 3) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)]))))))))) (.let2 (.sub
  .w64) (.var 2) (.imm 8) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1) (.var 0)
  (.let2D .udiv (.var 0) (.var 6) (.let1 (.sext .w32 .w64) (.imm 63) (.let2 (.shl .w64) (.imm 1)
  (.var 0) (.let2 (.mul .w64) (.var 2) (.var 9) (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.cmp
  .ule .w64) (.var 10) (.imm 32) (.jnz (.var 0) (.let2 (.shl .w64) (.var 1) (.var 8) (.let2D .udiv
  (.var 0) (.var 13) (.let2 (.shl .w64) (.var 3) (.var 10) (.let2 (.mul .w64) (.var 1) (.var 15)
  (.let2 (.sub .w64) (.var 1) (.var 0) (.let2 (.shl .w64) (.var 10) (.var 13) (.let2 (.add .w64)
  (.var 0) (.var 4) (.group [(.call 1 [(.var 18), (.var 0)] (.ret [(.var 0)]))] (.let2 (.cmp .ne
  .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump
  0 [(.var 1)]))))))))))) (.group [(.let2 (.cmp .ugt .w64) (.var 2) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.shl .w64) (.var 2) (.var 0) (.let2D .udiv (.var 0) (.var 18) (.let2 (.mul
  .w64) (.var 0) (.var 19) (.let2 (.sub .w64) (.var 2) (.var 0) (.let2 (.shl .w64) (.var 7) (.var
  4) (.let2 (.add .w64) (.var 0) (.var 3) (.let2 (.sub .w64) (.var 10) (.var 6) (.jump 1 [(.var
  0), (.var 1), (.var 3)]))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 11) (.jnz (.var 0)
  (.jump 0 [(.imm 11)]) (.jump 0 [(.var 4)])))) (.group [(.call 1 [(.var 15), (.var 0)] (.ret
  [(.var 0)]))] (.let2 (.cmp .ne .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.let2 .or (.var 3) (.imm
  1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 3)]))))))] (.jump 0 [(.var 8), (.var 5), (.var
  1)])))))))))))))))] (.let2 (.cmp .ugt .w64) (.var 3) (.imm 52) (.jnz (.var 0) (.let2 (.sub .w64)
  (.var 4) (.imm 52) (.let2 (.lshr .w64) (.var 8) (.var 0) (.let2 (.shl .w64) (.imm 1) (.var 1)
  (.let2 (.sub .w64) (.var 0) (.imm 1) (.let2 .and (.var 11) (.var 0) (.let2 (.sub .w64) (.var 4)
  (.imm 1) (.let2 (.shl .w64) (.imm 1) (.var 0) (.group [(.jump 1 [(.var 1), (.var 0), (.imm
  52)])] (.group [(.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 2 [(.var 1), (.var 0)])]
  (.let1 (.sext .w32 .w64) (.imm 53) (.let2 (.shl .w64) (.imm 1) (.var 0) (.let2 (.cmp .uge .w64)
  (.var 2) (.var 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.lshr .w64) (.var 4)
  (.var 0) (.let2 (.add .w64) (.var 17) (.imm 1) (.jump 0 [(.var 0), (.var 1)])))) (.jump 0 [(.var
  15), (.var 3)])))))))] (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.jump 0 [])
  (.let2 (.cmp .eq .w64) (.var 3) (.var 1) (.jnz (.var 0) (.let2 .and (.var 7) (.imm 1) (.let2
  (.cmp .ne .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 15), (.var 9)]))))
  (.jump 1 [(.var 13), (.var 7)])))))))))))))) (.jump 0 [(.var 4), (.var 7), (.var
  4)])))))))))))))
theorem okLeaf_7 : UTblOkAt vibesatHostModule vibesatSigs 0 7 (.leaf uf_7) :=
  okLeaf_of_get 7 uf_7 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_16 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .eq .w64) (.var 0) (.imm 32) (.jnz (.var 0) (.jump 0
  [(.imm 1)]) (.let2 (.cmp .uge .w64) (.var 1) (.imm 9) (.jnz (.var 0) (.let2 (.cmp .ule .w64)
  (.var 2) (.imm 13) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)]))) (.jump 0 [(.imm
  0)]))))))
theorem okLeaf_16 : UTblOkAt vibesatHostModule vibesatSigs 0 16 (.leaf uf_16) :=
  okLeaf_of_get 16 uf_16 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_17 : UFlat :=
  (.group [(.ret [(.var 0)])] (.let2 (.cmp .uge .w64) (.var 0) (.imm 48) (.jnz (.var 0) (.let2
  (.cmp .ule .w64) (.var 1) (.imm 57) (.jnz (.var 0) (.jump 0 [(.imm 1)]) (.jump 0 [(.imm 0)])))
  (.jump 0 [(.imm 0)]))))
theorem okLeaf_17 : UTblOkAt vibesatHostModule vibesatSigs 0 17 (.leaf uf_17) :=
  okLeaf_of_get 17 uf_17 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_18 : UFlat :=
  (.group [(.ret [(.var 0)])] (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 1) (.jnz (.var 0)
  (.load 1 (.var 1) (.let1 .id (.var 0) (.group [(.jump 1 [(.var 0)])] (.call 16 [(.var 0)] (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.let2 (.cmp .eq .w64) (.var
  1) (.imm 99) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 1) (.group [(.jump 1 [(.var 0)])]
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.let2 (.cmp .eq .w64) (.var 1) (.imm 10) (.jnz
  (.var 0) (.jump 1 [(.var 1)]) (.jump 0 [(.var 1)])))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var
  0)])))) (.jump 2 [(.var 5)])))))))) (.jump 1 [(.var 1)])))] (.jump 0 [(.var 1)])))
theorem okLeaf_18 : UTblOkAt vibesatHostModule vibesatSigs 0 18 (.leaf uf_18) :=
  okLeaf_of_get 18 uf_18 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_19 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)]
  (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1) (.group [(.let2 (.add .w64) (.var 8) (.imm
  16) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))] (.group [(.let2 (.cmp .ult .w64) (.var 0)
  (.var 9) (.jnz (.var 0) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 16 [(.var 0)] (.jnz (.var
  0) (.let2 (.add .w64) (.var 4) (.imm 1) (.jump 0 [(.var 0)])) (.jump 1 [(.var 4)]))))) (.jump 1
  [(.var 1)])))] (.jump 0 [(.var 0)])))) (.ret [(.imm 0)])))))))))
theorem okLeaf_19 : UTblOkAt vibesatHostModule vibesatSigs 0 19 (.leaf uf_19) :=
  okLeaf_of_get 19 uf_19 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_20 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var
  3) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id (.var 0) (.call 17 [(.var 0)]
  (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 48) (.let2 (.add .w64) (.var 5) (.imm 1)
  (.group [(.let2 (.add .w64) (.var 10) (.imm 16) (.store 8 (.var 2) (.var 0) (.let2 (.add .w64)
  (.var 11) (.imm 24) (.store 8 (.var 2) (.var 0) (.ret [(.imm 1)])))))] (.group [(.let2 (.cmp
  .ult .w64) (.var 1) (.var 11) (.jnz (.var 0) (.load 1 (.var 2) (.let1 .id (.var 0) (.call 17
  [(.var 0)] (.jnz (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 10) (.let2 (.sub .w64) (.var 2)
  (.imm 48) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.imm 268435456)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 9) (.imm 1) (.jump 0 [(.var 0), (.var
  2)]))))))) (.call 16 [(.var 1)] (.jnz (.var 0) (.jump 1 [(.var 6), (.var 5)]) (.ret [(.imm
  0)]))))))) (.jump 1 [(.var 2), (.var 1)])))] (.jump 0 [(.var 0), (.var 1)]))))) (.ret [(.imm
  0)])))))))))
theorem okLeaf_20 : UTblOkAt vibesatHostModule vibesatSigs 0 20 (.leaf uf_20) :=
  okLeaf_of_get 20 uf_20 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_21 : UFlat :=
  (.call 18 [(.var 2), (.var 1)] (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret
  [(.imm 0)]) (.load 1 (.var 1) (.let1 (.trunc .w8) (.imm 112) (.let1 .id (.var 1) (.let1 .id
  (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 6) (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call
  19 [(.var 10), (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 16) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.var 13) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64)
  (.var 14) (.var 1) (.let2 (.cmp .ult .w64) (.var 0) (.imm 3) (.jnz (.var 0) (.ret [(.imm 0)])
  (.load 1 (.var 3) (.let1 (.trunc .w8) (.imm 99) (.let1 .id (.var 1) (.let1 .id (.var 1) (.let2
  (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 8)
  (.imm 1) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 110) (.let1 .id (.var 1) (.let1 .id (.var
  1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 14) (.imm 2) (.load 1 (.var 0) (.let1 (.trunc .w8) (.imm 102) (.let1 .id (.var 1) (.let1
  .id (.var 1) (.let2 (.cmp .ne .w32) (.var 1) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2
  (.add .w64) (.var 20) (.imm 3) (.let2 (.add .w64) (.var 33) (.imm 16) (.store 8 (.var 1) (.var
  0) (.call 19 [(.var 35), (.var 34)] (.jnz (.var 0) (.call 20 [(.var 36), (.var 35)] (.jnz (.var
  0) (.let2 (.add .w64) (.var 36) (.imm 24) (.load 8 (.var 0) (.call 19 [(.var 39), (.var 38)]
  (.jnz (.var 0) (.call 20 [(.var 40), (.var 39)] (.jnz (.var 0) (.let2 (.add .w64) (.var 40)
  (.imm 24) (.load 8 (.var 0) (.store 8 (.var 4) (.var 42) (.let2 (.add .w64) (.var 42) (.imm 8)
  (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))) (.ret [(.imm 0)]))) (.ret [(.imm 0)])))))
  (.ret [(.imm 0)]))) (.ret [(.imm 0)]))))))))))))))))))))))))))))))))) (.ret [(.imm
  0)])))))))))))))))
theorem okLeaf_21 : UTblOkAt vibesatHostModule vibesatSigs 0 21 (.leaf uf_21) :=
  okLeaf_of_get 21 uf_21 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_22 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 16) (.load 8 (.var 0) (.call 18 [(.var 0), (.var 3)] (.let2
  (.cmp .uge .w64) (.var 0) (.var 4) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 1 (.var 1) (.let1 .id
  (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 45) (.jnz (.var 0) (.let2 (.add .w64) (.var 4)
  (.imm 1) (.let2 (.add .w64) (.var 8) (.imm 16) (.store 8 (.var 1) (.var 0) (.call 20 [(.var 10),
  (.var 9)] (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 24) (.load 8 (.var 0) (.let2 (.cmp
  .ult .w64) (.var 0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.load 8 (.var 13) (.let2 (.cmp
  .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.sub .w64) (.var 3) (.imm
  1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 .or (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 19) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)])))))))))))))) (.ret [(.imm 0)])))))) (.let2 (.add .w64) (.var 7) (.imm 16) (.store 8 (.var
  5) (.var 0) (.call 20 [(.var 9), (.var 8)] (.jnz (.var 0) (.let2 (.add .w64) (.var 9) (.imm 24)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.ret [(.imm 1)])
  (.load 8 (.var 12) (.let2 (.cmp .ugt .w64) (.var 2) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)])
  (.let2 (.sub .w64) (.var 3) (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var
  1) (.var 0) (.let2 (.add .w64) (.var 17) (.imm 24) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  2)]))))))))))))) (.ret [(.imm 0)]))))))))))))))
theorem okLeaf_22 : UTblOkAt vibesatHostModule vibesatSigs 0 22 (.leaf uf_22) :=
  okLeaf_of_get 22 uf_22 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_36 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 0) (.imm 63) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64)
  (.var 2) (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 3) (.imm 4) (.let2 (.add .w64)
  (.var 1) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 6) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 32) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 .or (.var 7) (.var 0) (.ret [(.var 0)])))))))))))))))))
theorem okLeaf_36 : UTblOkAt vibesatHostModule vibesatSigs 0 36 (.leaf uf_36) :=
  okLeaf_of_get 36 uf_36 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_37 : UFlat :=
  (.let2 (.cmp .uge .w64) (.var 1) (.imm 63) (.jnz (.var 0) (.ret []) (.let2 (.add .w64) (.var 3)
  (.imm 432) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 1)
  (.var 0) (.let1 (.trunc .w32) (.var 5) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 7)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 32) (.let2 (.lshr .w64) (.var 10) (.var 0) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 3) (.ret []))))))))))))))))
theorem okLeaf_37 : UTblOkAt vibesatHostModule vibesatSigs 0 37 (.leaf uf_37) :=
  okLeaf_of_get 37 uf_37 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_39 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 776) (.load 8 (.var 0) (.let2 (.lshr .w32) (.var 2) (.imm 1)
  (.let1 .id (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 2) (.jnz (.var 0) (.ret []) (.let2
  (.add .w64) (.var 6) (.imm 800) (.load 8 (.var 0) (.let1 .id (.var 4) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 2) (.var 0) (.load 4 (.var 0) (.group [(.let1 .id (.var 9)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.let2 .or (.var 4)
  (.imm 8) (.let2 .or (.var 0) (.var 4) (.store 4 (.var 0) (.var 2) (.group [(.ret [])] (.let2
  .and (.var 6) (.var 5) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.call 36 [(.var
  20), (.imm 24)] (.let2 (.add .w64) (.var 0) (.imm 1) (.call 37 [(.var 22), (.imm 24), (.var 0)]
  (.jump 0 [])))) (.jump 0 [])))))))))))] (.let2 .and (.var 11) (.imm 1) (.let2 (.cmp .ne .w32)
  (.var 0) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 64)]) (.jump 0 [(.imm 32)])))))))))))))))))
theorem okLeaf_39 : UTblOkAt vibesatHostModule vibesatSigs 0 39 (.leaf uf_39) :=
  okLeaf_of_get 39 uf_39 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_42 : UFlat :=
  (.let2 (.add .w64) (.var 1) (.imm 112) (.load 8 (.var 0) (.let2 (.add .w64) (.var 3) (.imm 48)
  (.load 8 (.var 0) (.let1 .id (.var 4) (.let2 (.add .w64) (.var 0) (.imm 3) (.let2 (.cmp .ugt
  .w64) (.var 0) (.var 2) (.jnz (.var 0) (.let1 (.trunc .w32) (.var 3) (.ret [(.var 0)])) (.let1
  .id (.var 7) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 7) (.var 0) (.load 4
  (.var 0) (.let1 .id (.var 11) (.let2 (.add .w64) (.var 0) (.imm 2) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 12) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 16) (.let2
  (.add .w64) (.var 0) (.imm 3) (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.var 16) (.jnz (.var 0) (.let1 (.trunc .w32) (.var 17) (.ret [(.var
  0)])) (.group [(.let1 (.trunc .w32) (.var 0) (.ret [(.var 0)]))] (.let2 .and (.var 10) (.imm
  8388608) (.let2 (.cmp .ne .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.group [(.group [(.group
  [(.jump 3 [(.var 0)])] (.let2 (.cmp .ult .w64) (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 1) (.imm 1) (.jump 0 [(.var 0)])) (.jump 0 [(.var 1)]))))] (.let2 (.cmp .ult .w64)
  (.var 0) (.var 20) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var
  24) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .ne .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 5) (.imm 1) (.jump 1 [(.var 0)])) (.jump 0 [])))))) (.jump 0 []))))]
  (.jump 0 [(.var 3)])) (.jump 0 [(.var 3)]))))))))))))))))))))))))))))
theorem okLeaf_42 : UTblOkAt vibesatHostModule vibesatSigs 0 42 (.leaf uf_42) :=
  okLeaf_of_get 42 uf_42 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_43 : UFlat :=
  (.let1 .id (.var 2) (.let2 (.add .w64) (.imm 3) (.var 0) (.let2 (.add .w64) (.var 5) (.imm 32)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 7) (.imm 48) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm
  4294967295)]) (.let2 (.add .w64) (.var 11) (.imm 48) (.load 8 (.var 0) (.let2 (.add .w64) (.var
  0) (.var 8) (.let2 (.add .w64) (.var 14) (.imm 48) (.store 8 (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 15) (.imm 112) (.load 8 (.var 0) (.group [(.let2 (.mul .w64) (.var 5) (.imm 4)
  (.let2 (.add .w64) (.var 2) (.var 0) (.group [(.let2 .or (.var 3) (.var 0) (.store 4 (.var 0)
  (.var 2) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 7) (.var 0) (.store 4 (.imm 2) (.var 0) (.let2 (.add .w64) (.var 12) (.imm 2) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.store 4 (.var 27) (.var 0)
  (.ret [(.var 15)])))))))))))] (.jnz (.var 17) (.jump 0 [(.imm 4194304)]) (.jump 0 [(.imm
  0)])))))] (.let2 (.cmp .ugt .w32) (.var 15) (.imm 524287) (.jnz (.var 0) (.jump 0 [(.imm
  524287)]) (.jump 0 [(.var 16)]))))))))))))))))))))
theorem okLeaf_43 : UTblOkAt vibesatHostModule vibesatSigs 0 43 (.leaf uf_43) :=
  okLeaf_of_get 43 uf_43 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_44 : UFlat :=
  (.group [(.ret [])] (.group [(.jnz (.imm 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.cmp .uge .w64) (.var 0) (.var 4)
  (.jnz (.var 0) (.jump 1 [(.var 4)]) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2
  (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15)
  (.var 0) (.load 4 (.var 0) (.group [(.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64)
  (.var 19) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 26) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .uge .w32) (.var 0) (.var 9) (.jnz (.var 0)
  (.jump 2 [(.var 25)]) (.let2 (.mul .w64) (.var 25) (.imm 4) (.let2 (.add .w64) (.var 29) (.var
  0) (.let2 (.mul .w64) (.var 13) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.load 4 (.var 0)
  (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var 34)
  (.var 0) (.store 4 (.var 14) (.var 0) (.jump 1 [(.var 18)])))))))))))))))))))))] (.let2 (.add
  .w64) (.var 10) (.imm 1) (.let2 (.cmp .ult .w64) (.var 0) (.var 15) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 12) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64)
  (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0)
  (.load 4 (.var 0) (.group [(.jump 1 [(.var 1), (.var 0)])] (.let2 (.cmp .ugt .w32) (.var 0)
  (.var 12) (.jnz (.var 0) (.let2 (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0), (.var 2)]))
  (.jump 0 [(.var 23), (.var 13)])))))))))))))) (.jump 0 [(.var 12), (.var 2)])))))))))))))))))))
  (.jump 1 [(.var 0)]))] (.jump 0 [(.var 1)])))
theorem okLeaf_44 : UTblOkAt vibesatHostModule vibesatSigs 0 44 (.leaf uf_44) :=
  okLeaf_of_get 44 uf_44 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_46 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 0) (.imm
  1) (.jnz (.var 0) (.let2 (.add .w64) (.var 3) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret [])))
  (.let2 (.add .w64) (.var 3) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 7) (.imm 104) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 9) (.imm 120) (.load 8 (.var 0) (.let2 (.add .w64) (.var 11) (.imm 408)
  (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 3) (.var 11) (.jnz (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 5) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 13) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group
  [(.let2 (.add .w64) (.var 14) (.imm 1) (.jump 1 [(.var 4), (.var 0), (.var 3), (.var 2), (.var
  1)]))] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 11) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var
  0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 26) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump 0 [(.var 22), (.var 20), (.var
  19), (.var 18)])))))) (.group [(.group [(.let2 (.mul .w64) (.var 20) (.imm 4) (.let2 (.add .w64)
  (.var 22) (.var 0) (.let1 (.trunc .w32) (.var 21) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64)
  (.var 23) (.imm 1) (.jump 2 [(.var 0), (.var 4), (.var 13), (.var 5)]))))))] (.let2 (.cmp .ugt
  .w64) (.var 8) (.var 17) (.jnz (.var 0) (.jump 0 [(.var 9)]) (.jump 0 [(.var 18)]))))] (.let2
  (.cmp .ult .w64) (.var 7) (.var 15) (.jnz (.var 0) (.jump 0 [(.imm 0)]) (.jump 0 [(.var
  15)]))))))))))))))))))) (.let2 (.cmp .eq .w64) (.var 5) (.imm 0) (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 23) (.imm 56) (.store 8 (.imm 1) (.var 0)
  (.let2 (.add .w64) (.var 24) (.imm 464) (.store 8 (.imm 0) (.var 0) (.ret []))))))))) (.group
  [(.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 8) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1)
  (.imm 4) (.let2 (.add .w64) (.var 11) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id
  (.var 7) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var
  0) (.load 4 (.var 0) (.let1 .id (.var 0) (.group [(.let2 (.add .w64) (.var 20) (.var 0) (.let2
  (.add .w64) (.var 20) (.imm 1) (.jump 1 [(.var 1), (.var 0)])))] (.let2 (.cmp .ne .w64) (.var 8)
  (.var 20) (.jnz (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 2) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 23) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 35) (.var 0) (.let2 (.add .w64) (.var 14) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w64) (.var 8) (.imm 1) (.jump 0 [(.var 0)])))))))))) (.let1 .id (.var 18) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 39) (.var 0) (.let1 (.trunc .w32) (.var 28) (.store 4 (.var 0) (.var 1) (.jump
  1 []))))))))))] (.jump 0 [(.imm 0)])) (.jump 0 [])))))))))))))))))))))) (.let2 (.add .w64) (.var
  23) (.imm 56) (.store 8 (.var 3) (.var 0) (.let2 (.add .w64) (.var 24) (.imm 464) (.store 8
  (.imm 0) (.var 0) (.ret [])))))))] (.jump 0 [(.imm 1), (.imm 0)]))] (.jnz (.var 2) (.jump 0 [])
  (.let2 (.cmp .ugt .w64) (.var 6) (.imm 1) (.jnz (.var 0) (.group [(.jump 1 [])] (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 256)
  (.let2 (.add .w64) (.var 24) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .ule .w64) (.var 4) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 18) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 21) (.var 0) (.call 45 [(.var 26), (.var 22), (.var 4), (.var 0), (.var 21),
  (.var 19)] (.jump 0 [])))))))) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 29) (.imm 40)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 31) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64)
  (.var 2) (.var 0) (.let2 (.add .w64) (.var 20) (.imm 256) (.let2 (.cmp .uge .w64) (.var 1) (.var
  0) (.jnz (.var 0) (.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 40) (.imm 56)
  (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0)
  (.let2 (.mul .w64) (.var 30) (.imm 4) (.let2 (.add .w64) (.var 1) (.var 0) (.call 45 [(.var 37),
  (.var 33), (.var 6), (.var 0), (.var 32), (.var 30)] (.jump 0 [])))))))))))) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.lshr .w64) (.var 23) (.var 0) (.group [(.let2 (.cmp .ugt .w64) (.var 0)
  (.imm 0) (.jnz (.var 0) (.let2 (.sub .w64) (.var 1) (.imm 1) (.call 44 [(.var 32), (.var 28),
  (.var 0), (.var 27)] (.jump 0 [(.var 0)]))) (.let2 (.sub .w64) (.var 26) (.imm 1) (.group
  [(.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  36) (.var 0) (.let2 (.mul .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 38) (.var 0) (.load 4
  (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.mul .w64) (.var 11) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.store 4 (.var 8) (.var 0) (.call 44 [(.var 46), (.var 42), (.imm 0), (.var
  13)] (.let2 (.sub .w64) (.var 13) (.imm 1) (.jump 0 [(.var 0)]))))))))))))))))) (.jump 2 [])))]
  (.jump 0 [(.var 0)])))))] (.jump 0 [(.var 0)]))))))))))))))))))))))) (.jump 0 [])))))))))]
  (.jump 0 [(.imm 0), (.imm 0), (.imm 0), (.imm 0), (.imm 1)]))))))))))))))))
theorem okLeaf_46 : UTblOkAt vibesatHostModule vibesatSigs 0 46 (.leaf uf_46) :=
  okLeaf_of_get 46 uf_46 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_47 : UFlat :=
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.group [(.group [(.let2 (.add .w64) (.var 12) (.imm
  104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 120) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 40) (.load 8 (.var 0) (.let1 .id (.var 17) (.let1 (.sext .w32 .w64) (.imm
  1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let1 .id (.var 24) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2
  (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 16) (.var 0) (.load 4 (.var 0) (.let1 .id
  (.var 0) (.let1 .id (.var 29) (.group [(.group [(.group [(.group [(.group [(.let2 (.add .w64)
  (.var 39) (.imm 56) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 4) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 2) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 29) (.var 0) (.let2 (.add .w64) (.var 9) (.var 4) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2
  (.add .w64) (.var 13) (.var 8) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 36)
  (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1) (.jump 0
  [(.var 0)])))))))))))))) (.let2 (.add .w64) (.var 2) (.var 5) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 29) (.var 0) (.store 4 (.var 44) (.var 0) (.group [(.let2 (.add
  .w64) (.var 8) (.var 12) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 9) (.jnz (.var 0)
  (.let2 (.add .w64) (.var 8) (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 35) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 1)
  (.jump 0 [(.var 0)])))))) (.let1 .id (.var 48) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl
  .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 39) (.var
  0) (.let1 (.trunc .w32) (.var 13) (.store 4 (.var 0) (.var 1) (.let1 .id (.var 54) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 46) (.var 0) (.let2 (.add .w64)
  (.var 23) (.var 27) (.let1 (.trunc .w32) (.var 0) (.store 4 (.var 0) (.var 2) (.let2 (.add .w64)
  (.var 63) (.imm 464) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.var 27) (.let2 (.add .w64)
  (.var 28) (.var 32) (.let2 (.sub .w64) (.var 28) (.var 0) (.let2 (.add .w64) (.var 2) (.var 0)
  (.let2 (.add .w64) (.var 69) (.imm 464) (.store 8 (.var 1) (.var 0) (.let2 (.add .w64) (.var 29)
  (.var 31) (.let2 (.add .w64) (.var 71) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))))))))))))))] (.jump 0 [(.var 0)])))] (.let2 (.cmp .eq .w32) (.var 42)
  (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 6) (.var 9) (.let2 (.add .w64) (.var 0) (.imm
  1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.store 4 (.var
  48) (.var 0) (.jump 0 [])))))) (.jump 0 []))))))))))] (.jump 0 [(.imm 0)]))))] (.let2 (.add
  .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp
  .ugt .w64) (.var 3) (.var 0) (.jnz (.var 0) (.group [(.group [(.let2 (.add .w64) (.var 43) (.imm
  56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 27) (.var 0) (.let2 (.cmp .ugt .w64) (.var 3)
  (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.jump 2 [(.var 6), (.var 5), (.var 4)]))))))] (.let2
  (.add .w64) (.var 42) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 26) (.var 0) (.let2
  (.cmp .ugt .w64) (.var 9) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 4) (.var 12) (.jump 0
  [(.var 0)])) (.jump 0 [(.var 10)])))))))] (.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)] (.let1 .id
  (.var 42) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.load 4 (.var 0) (.let1 .id (.var
  0) (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0)
  (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 41) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.jump 0 [(.var 8), (.var
  0)]))))))))))))))))) (.jump 0 [(.var 18), (.var 10)])))))) (.jump 0 [(.var 15), (.var 7), (.var
  4)])))))))] (.let2 (.add .w64) (.var 2) (.var 1) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 4) (.var 3) (.jump 0 [(.var 0)])) (.jump 0 [(.var 2)])))))]
  (.let2 (.cmp .eq .w64) (.var 1) (.imm 0) (.jnz (.var 0) (.jump 0 [(.imm 2)]) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 3) (.var 0) (.jump 0 [(.var 0)]))))))] (.jnz (.var 22)
  (.let2 (.add .w64) (.var 9) (.var 1) (.group [(.let2 (.add .w64) (.var 0) (.var 1) (.let2 (.add
  .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .ule .w64) (.var 2) (.var 0) (.jnz
  (.var 0) (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 24) (.var 0) (.load 4
  (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.mul
  .w64) (.var 8) (.imm 4) (.let2 (.add .w64) (.var 28) (.var 0) (.store 4 (.var 43) (.var 0)
  (.group [(.let1 .id (.var 44) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 36) (.var 0) (.let2 (.add .w64) (.var 18) (.var 17) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 2) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 53) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 21) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 56) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 24) (.let2 (.add .w64)
  (.var 59) (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))))]
  (.let2 (.cmp .eq .w32) (.var 41) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 11) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 32) (.var 0) (.store 4 (.var 46)
  (.var 0) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.cmp .eq .w32) (.var 39) (.imm 1) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 9) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 30) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.jump 2 [])))))))))) (.jump 1 [])))))) (.jump 1
  []))))))] (.let2 (.add .w64) (.var 35) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var
  2) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 38) (.imm 56) (.load 8 (.var 0) (.let2 (.sub
  .w64) (.var 22) (.var 0) (.let2 (.cmp .ule .w64) (.var 7) (.var 0) (.jnz (.var 0) (.let2 (.mul
  .w64) (.var 7) (.imm 4) (.let2 (.add .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0)
  (.group [(.let1 .id (.var 43) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 35) (.var 0) (.let2 (.add .w64) (.var 17) (.var 16) (.let1 (.trunc .w32) (.var 0)
  (.store 4 (.var 0) (.var 2) (.let2 (.add .w64) (.var 17) (.var 18) (.let2 (.add .w64) (.var 53)
  (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq .w32)
  (.var 40) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1) (.let2 (.mul .w64) (.var
  0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var 0) (.store 4 (.var 45) (.var 0) (.jump 0 [])))))
  (.jump 0 []))))))) (.jump 0 [])))))) (.jump 0 []))))))) (.jump 0 [])))] (.let2 (.cmp .eq .w64)
  (.var 1) (.imm 0) (.jnz (.var 0) (.let2 (.cmp .eq .w64) (.var 10) (.imm 0) (.jnz (.var 0)
  (.group [(.let2 (.add .w64) (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20)
  (.var 0) (.let2 (.cmp .ugt .w64) (.var 5) (.var 0) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add
  .w64) (.var 40) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 27) (.var 0) (.store 4 (.var 42) (.var 0) (.group [(.let1 .id (.var 43) (.let1
  (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 34) (.var 0) (.let1 (.trunc .w32) (.var 7) (.store 4 (.var 0)
  (.var 1) (.let1 .id (.var 49) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1)
  (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 41) (.var 0) (.store 4 (.var 52) (.var 0) (.let2 (.add .w64) (.var 14) (.var 22)
  (.let2 (.add .w64) (.var 57) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  1)]))))))))))))))))))] (.let2 (.cmp .eq .w32) (.var 40) (.imm 2) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 3) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 31) (.var
  0) (.store 4 (.var 45) (.var 0) (.jump 0 []))))) (.jump 0 []))))))))))))))] (.let2 (.add .w64)
  (.var 36) (.imm 56) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 20) (.var 0) (.let2 (.cmp .ugt
  .w64) (.var 5) (.var 0) (.jnz (.var 0) (.let2 (.add .w64) (.var 40) (.imm 464) (.load 8 (.var 0)
  (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.call 46 [(.var 43)] (.jump 0 []))
  (.jump 0 []))))) (.jump 0 []))))))) (.jump 0 []))) (.jump 0 []))))))))))))))))))))))))))]
  (.group [(.let2 (.add .w64) (.var 11) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0)
  (.imm 3) (.let2 (.cmp .uge .w64) (.var 3) (.var 0) (.jnz (.var 0) (.call 46 [(.var 18)] (.jump 1
  [(.imm 1)])) (.jump 1 [(.var 7)])))))))))] (.let2 (.add .w64) (.var 11) (.imm 56) (.load 8 (.var
  0) (.let2 (.cmp .ugt .w64) (.var 0) (.imm 262144) (.jnz (.var 0) (.jump 0 []) (.let2 (.add .w64)
  (.var 14) (.imm 56) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64)
  (.var 17) (.imm 40) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 3) (.let2 (.cmp .uge
  .w64) (.var 3) (.var 0) (.jnz (.var 0) (.jump 0 []) (.jump 1 [(.var 10)])))))))))))))))] (.let2
  (.add .w64) (.var 10) (.imm 56) (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 0) (.jnz
  (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0) (.let2 (.cmp .ult .w64) (.var
  0) (.imm 1) (.jnz (.var 0) (.ret [(.imm 0)]) (.let2 (.add .w64) (.var 16) (.imm 120) (.load 8
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 2) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 21) (.imm 56)
  (.store 8 (.imm 1) (.var 0) (.jump 0 [(.imm 1)]))))))))))))) (.jump 0 [(.imm 0)]))))))] (.let2
  (.cmp .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 7) (.imm 2) (.jnz
  (.var 0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0 [])))))))))))
theorem okLeaf_47 : UTblOkAt vibesatHostModule vibesatSigs 0 47 (.leaf uf_47) :=
  okLeaf_of_get 47 uf_47 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_48 : UFlat :=
  (.let1 .id (.var 3) (.let2 (.add .w64) (.var 5) (.imm 776) (.load 8 (.var 0) (.let1 (.sext .w32
  .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.cmp .uge .w64) (.var 4) (.var 0)
  (.jnz (.var 0) (.ret [(.imm 0)]) (.group [(.let1 .id (.var 6) (.let2 (.add .w64) (.var 11) (.imm
  56) (.load 8 (.var 0) (.let2 (.add .w64) (.var 13) (.imm 40) (.load 8 (.var 0) (.group [(.let1
  (.trunc .w32) (.var 4) (.call 47 [(.var 16), (.var 15), (.var 14), (.var 13), (.var 0)] (.ret
  [(.var 0)])))] (.let2 (.cmp .ne .w64) (.var 2) (.imm 0) (.jnz (.var 0) (.group [(.let1 .id (.var
  15) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64)
  (.var 19) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64) (.var 21) (.imm 120) (.load 8 (.var 0)
  (.let2 (.mul .w64) (.var 4) (.imm 4) (.let2 (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0)
  (.let1 .id (.var 0) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 8) (.var 0) (.load 4 (.var 0) (.let1 .id (.var 0) (.let2 (.add .w64)
  (.var 5) (.var 0) (.group [(.jump 2 [])] (.let2 (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var
  0) (.group [(.let2 (.cmp .eq .w64) (.var 1) (.var 21) (.jnz (.var 0) (.let2 (.sub .w64) (.var
  20) (.var 22) (.let2 (.cmp .ule .w64) (.var 25) (.var 0) (.jnz (.var 0) (.let2 (.mul .w64) (.var
  4) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.store 4 (.var 37) (.var 0) (.group [(.let2
  (.add .w64) (.var 20) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20)
  (.var 0) (.let1 (.trunc .w32) (.var 10) (.let1 (.trunc .w32) (.var 32) (.let2 (.add .w32) (.var
  1) (.var 0) (.store 4 (.var 0) (.var 3) (.let2 (.add .w64) (.var 12) (.var 34) (.let2 (.add
  .w64) (.var 46) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))] (.let2 (.cmp
  .eq .w64) (.var 28) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 7) (.imm 1) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 19) (.var 0) (.store 4 (.var 40) (.var 0)
  (.jump 0 []))))) (.jump 0 []))))))) (.jump 1 [])))) (.jump 1 [])))] (.let2 (.add .w64) (.var 1)
  (.var 23) (.let2 (.cmp .ule .w64) (.var 0) (.var 22) (.jnz (.var 0) (.let2 (.mul .w64) (.var 3)
  (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0)
  (.imm 4294967295) (.jnz (.var 0) (.group [(.let2 (.mul .w64) (.var 7) (.imm 4) (.let2 (.add
  .w64) (.var 18) (.var 0) (.store 4 (.var 40) (.var 0) (.group [(.let2 (.add .w64) (.var 23)
  (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.let1
  (.trunc .w32) (.var 13) (.let1 (.trunc .w32) (.var 35) (.let2 (.add .w32) (.var 1) (.var 0)
  (.store 4 (.var 0) (.var 3) (.group [(.ret [(.imm 1)])] (.let2 (.add .w64) (.var 48) (.imm 464)
  (.load 8 (.var 0) (.let2 (.cmp .uge .w64) (.var 0) (.var 39) (.jnz (.var 0) (.let2 (.add .w64)
  (.var 51) (.imm 464) (.load 8 (.var 0) (.let2 (.sub .w64) (.var 0) (.var 42) (.let2 (.add .w64)
  (.var 54) (.imm 464) (.store 8 (.var 1) (.var 0) (.jump 0 [])))))) (.jump 0 [])))))))))))))]
  (.let2 (.cmp .eq .w64) (.var 31) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 10) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.store 4 (.var 43)
  (.var 0) (.jump 0 []))))) (.jump 0 [])))))))] (.let2 (.cmp .eq .w64) (.var 29) (.imm 1) (.jnz
  (.var 0) (.jump 0 []) (.let2 (.add .w64) (.var 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0) (.let2 (.cmp .eq .w32) (.var 0) (.imm
  4294967295) (.jnz (.var 0) (.jump 0 []) (.jump 1 [])))))))))) (.jump 0 [])))))) (.jump 0 [])))))
  (.let2 (.sub .w64) (.var 19) (.var 21) (.let2 (.cmp .ule .w64) (.var 24) (.var 0) (.jnz (.var 0)
  (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2 (.add .w64) (.var 14) (.var 0) (.store 4 (.var 36)
  (.var 0) (.group [(.let2 (.mul .w64) (.var 19) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0)
  (.let1 (.trunc .w32) (.var 27) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 22) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var 0) (.let1 (.trunc .w32)
  (.var 33) (.store 4 (.var 0) (.var 1) (.let2 (.add .w64) (.var 32) (.var 34) (.let2 (.add .w64)
  (.var 46) (.imm 56) (.store 8 (.var 1) (.var 0) (.ret [(.imm 1)])))))))))))))] (.let2 (.cmp .eq
  .w64) (.var 27) (.imm 2) (.jnz (.var 0) (.let2 (.add .w64) (.var 26) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 18) (.var 0) (.store 4 (.var 39) (.var 0) (.jump 0
  []))))) (.jump 0 []))))))) (.jump 0 []))))))))))))))))))))))))] (.group [(.let2 (.add .w64)
  (.var 16) (.imm 464) (.load 8 (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.mul .w64)
  (.var 6) (.imm 3) (.let2 (.cmp .ult .w64) (.var 1) (.var 0) (.jnz (.var 0) (.jump 1 []) (.jump 2
  [])))))))] (.let2 (.cmp .ule .w64) (.var 3) (.imm 262144) (.jnz (.var 0) (.let2 (.mul .w64)
  (.var 4) (.imm 4) (.let2 (.mul .w64) (.var 3) (.imm 3) (.let2 (.cmp .ult .w64) (.var 1) (.var 0)
  (.jnz (.var 0) (.jump 1 []) (.jump 0 []))))) (.jump 0 []))))) (.jump 0 [])))))))))] (.let2 (.cmp
  .ne .w32) (.var 6) (.imm 1) (.jnz (.var 0) (.let2 (.cmp .ne .w32) (.var 7) (.imm 2) (.jnz (.var
  0) (.ret [(.imm 0)]) (.jump 0 []))) (.jump 0 [])))))))))))
theorem okLeaf_48 : UTblOkAt vibesatHostModule vibesatSigs 0 48 (.leaf uf_48) :=
  okLeaf_of_get 48 uf_48 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_49 : UFlat :=
  (.call 46 [(.var 0)] (.ret []))
theorem okLeaf_49 : UTblOkAt vibesatHostModule vibesatSigs 0 49 (.leaf uf_49) :=
  okLeaf_of_get 49 uf_49 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_50 : UFlat :=
  (.call 48 [(.var 4), (.var 3), (.var 2), (.var 1), (.var 0)] (.ret [(.var 0)]))
theorem okLeaf_50 : UTblOkAt vibesatHostModule vibesatSigs 0 50 (.leaf uf_50) :=
  okLeaf_of_get 50 uf_50 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_72 : UFlat :=
  (.let2 (.add .w64) (.var 3) (.imm 136) (.load 8 (.var 0) (.let2 (.cmp .eq .w32) (.var 4) (.imm
  2) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 3) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let2
  .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm
  2147483647) (.let2 .or (.var 0) (.imm 2147483648) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.call 50 [(.var
  22), (.var 0), (.var 10), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 20) (.var 0) (.load 4 (.var 0)
  (.call 50 [(.var 27), (.var 0), (.var 9), (.imm 0), (.imm 1)] (.jnz (.var 0) (.let1 (.sext .w32
  .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 25) (.var 0) (.load
  4 (.var 0) (.call 39 [(.var 32), (.var 0)] (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 4) (.let2 (.add .w64) (.var 29) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 36),
  (.var 0)] (.let2 (.add .w64) (.var 36) (.imm 504) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0)
  (.imm 1) (.let2 (.add .w64) (.var 39) (.imm 504) (.store 8 (.var 1) (.var 0) (.ret [(.imm
  4294967294)])))))))))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm
  4) (.let2 (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.call 51 [(.var 32), (.var 0), (.imm
  1)] (.ret [(.imm 4294967295)])))))))))))) (.ret [(.imm 4294967295)]))))))))))))))))))) (.let2
  (.cmp .ult .w32) (.var 5) (.imm 3) (.jnz (.var 0) (.ret [(.imm 4294967295)]) (.call 43 [(.var
  7), (.var 6), (.var 5), (.var 4)] (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var
  0) (.ret [(.imm 4294967295)]) (.let2 (.add .w64) (.var 9) (.imm 112) (.load 8 (.var 0) (.group
  [(.let2 (.cmp .ult .w32) (.var 0) (.var 11) (.jnz (.var 0) (.let2 (.add .w64) (.var 5) (.imm 3)
  (.let1 .id (.var 2) (.let2 (.add .w64) (.var 1) (.var 0) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 6) (.var 0) (.let1 .id (.var 6) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 15) (.var 0) (.load 4 (.var 0) (.store 4 (.var 0) (.var 4) (.let2 (.add
  .w32) (.var 10) (.imm 1) (.jump 0 [(.var 0)])))))))))))) (.let1 (.sext .w32 .w64) (.imm 0)
  (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 10) (.var 0) (.load 4 (.var 0)
  (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var
  14) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1 (.trunc .w32) (.var
  14) (.call 50 [(.var 23), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 21) (.var 0)
  (.load 4 (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2
  (.add .w64) (.var 25) (.var 0) (.load 4 (.var 0) (.let2 .and (.var 0) (.imm 2147483647) (.let1
  (.trunc .w32) (.var 25) (.call 50 [(.var 34), (.var 6), (.var 1), (.var 0), (.imm 2)] (.jnz
  (.var 0) (.group [(.ret [(.var 27)])] (.jnz (.var 32) (.let2 (.add .w64) (.var 35) (.imm 496)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1) (.let2 (.add .w64) (.var 38) (.imm 496)
  (.store 8 (.var 1) (.var 0) (.group [(.jump 1 [])] (.let2 (.add .w64) (.var 39) (.imm 480)
  (.load 8 (.var 0) (.let2 (.cmp .eq .w64) (.var 0) (.imm 4294967295) (.jnz (.var 0) (.let2 (.add
  .w64) (.var 42) (.imm 480) (.store 8 (.var 35) (.var 0) (.jump 0 []))) (.jump 0 [])))))))))))
  (.let2 (.add .w64) (.var 35) (.imm 488) (.load 8 (.var 0) (.let2 (.add .w64) (.var 0) (.imm 1)
  (.let2 (.add .w64) (.var 38) (.imm 488) (.store 8 (.var 1) (.var 0) (.group [(.let2 (.cmp .ult
  .w32) (.var 0) (.var 39) (.jnz (.var 0) (.let1 .id (.var 1) (.let2 (.mul .w64) (.var 0) (.imm 4)
  (.let2 (.add .w64) (.var 38) (.var 0) (.load 4 (.var 0) (.call 39 [(.var 45), (.var 0)] (.let2
  (.add .w32) (.var 5) (.imm 1) (.jump 0 [(.var 0)]))))))) (.jump 1 [])))] (.jump 0 [(.imm
  0)]))))))))) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add
  .w64) (.var 32) (.var 0) (.load 4 (.var 0) (.call 51 [(.var 39), (.var 0), (.imm 2)] (.let2
  (.add .w64) (.var 39) (.imm 48) (.store 8 (.var 32) (.var 0) (.ret [(.imm
  4294967295)])))))))))))))))))))) (.let2 (.add .w64) (.var 24) (.imm 48) (.store 8 (.var 17)
  (.var 0) (.ret [(.imm 4294967295)])))))))))))))))))] (.jump 0 [(.imm 0)])))))))))))))
theorem okLeaf_72 : UTblOkAt vibesatHostModule vibesatSigs 0 72 (.leaf uf_72) :=
  okLeaf_of_get 72 uf_72 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_77 : UFlat :=
  (.let2 (.sub .w64) (.var 0) (.imm 2304) (.group [(.let2 (.cmp .ult .w64) (.var 0) (.imm 288)
  (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 8) (.let2 (.add .w64) (.var 3) (.var 0) (.store
  8 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var 0)]))))) (.let2 (.add
  .w64) (.var 3) (.imm 560) (.load 8 (.var 0) (.let2 .and (.var 0) (.imm 127) (.let2 (.mul .w64)
  (.imm 1) (.imm 8) (.let2 (.add .w64) (.var 6) (.var 0) (.let1 (.sext .w32 .w64) (.imm 63) (.let2
  (.shl .w64) (.imm 1) (.var 0) (.let1 (.sext .w32 .w64) (.imm 56) (.let2 (.shl .w64) (.var 5)
  (.var 0) (.let2 .or (.var 2) (.var 0) (.store 8 (.var 0) (.var 5) (.let2 (.mul .w64) (.imm 6)
  (.imm 8) (.let2 (.add .w64) (.var 13) (.var 0) (.store 8 (.imm 4607182418800017408) (.var 0)
  (.let2 (.add .w64) (.imm 6) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64)
  (.var 16) (.var 0) (.store 8 (.imm 4607182418800017408) (.var 0) (.let2 (.mul .w64) (.imm 8)
  (.imm 8) (.let2 (.add .w64) (.var 18) (.var 0) (.store 8 (.imm 2) (.var 0) (.let2 (.add .w64)
  (.imm 8) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add .w64) (.var 21) (.var 0)
  (.store 8 (.imm 2) (.var 0) (.let2 (.mul .w64) (.imm 10) (.imm 8) (.let2 (.add .w64) (.var 23)
  (.var 0) (.store 8 (.imm 6) (.var 0) (.let2 (.add .w64) (.imm 10) (.imm 1) (.let2 (.mul .w64)
  (.var 0) (.imm 8) (.let2 (.add .w64) (.var 26) (.var 0) (.store 8 (.imm 6) (.var 0) (.let2 (.mul
  .w64) (.imm 13) (.imm 8) (.let2 (.add .w64) (.var 28) (.var 0) (.store 8 (.imm 2) (.var 0)
  (.let2 (.mul .w64) (.imm 24) (.imm 8) (.let2 (.add .w64) (.var 30) (.var 0) (.store 8 (.imm 0)
  (.var 0) (.let2 (.add .w64) (.imm 24) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 8) (.let2 (.add
  .w64) (.var 33) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.imm 0) (.imm 8) (.let2
  (.add .w64) (.var 35) (.var 0) (.store 8 (.imm 5563713847938078769) (.var 0) (.ret
  []))))))))))))))))))))))))))))))))))))))))))))))))] (.jump 0 [(.imm 0)])))
theorem okLeaf_77 : UTblOkAt vibesatHostModule vibesatSigs 0 77 (.leaf uf_77) :=
  okLeaf_of_get 77 uf_77 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_104 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let1 (.sext .w32 .w64) (.imm 1)
  (.let2 (.shl .w64) (.var 1) (.var 0) (.let2 (.add .w64) (.var 4) (.imm 64) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 6) (.imm 880) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 808)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 10) (.imm 104) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 12) (.imm 816) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 864) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 16) (.imm 872) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 15) (.jnz (.var 0) (.let2 (.add .w64) (.var 14) (.var 1) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 3) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 14) (.var 5) (.let1 (.trunc .w8) (.imm 0)
  (.store 1 (.var 0) (.var 1) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 8) (.var
  0) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 17) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let1 (.sext .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 12) (.var 0) (.let2 (.add
  .w64) (.var 0) (.imm 1) (.let2 (.mul .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 22) (.var
  0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 16) (.imm 4) (.let2 (.add .w64) (.var
  22) (.var 0) (.let1 (.trunc .w32) (.var 18) (.store 4 (.var 0) (.var 1) (.let2 (.mul .w64) (.var
  19) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul
  .w64) (.var 21) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0) (.var 0)
  (.let2 (.add .w64) (.var 23) (.imm 1) (.jump 0 [(.var 0)])))))))))))))))))))))))))))))))) (.let2
  (.add .w64) (.var 20) (.imm 120) (.load 8 (.var 0) (.group [(.let2 (.add .w64) (.var 22) (.imm
  232) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 264) (.load 8 (.var 0) (.let1 (.sext
  .w32 .w64) (.imm 1) (.let2 (.shl .w64) (.var 1) (.var 0) (.group [(.let2 (.cmp .ult .w64) (.var
  0) (.var 1) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64) (.var 7)
  (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0 [(.var
  0)]))))) (.let2 (.add .w64) (.var 30) (.imm 432) (.load 8 (.var 0) (.group [(.let2 (.cmp .ult
  .w64) (.var 0) (.imm 64) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add .w64)
  (.var 3) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 3) (.imm 1) (.jump 0
  [(.var 0)]))))) (.let2 (.add .w64) (.var 34) (.imm 936) (.load 8 (.var 0) (.group [(.let2 (.cmp
  .ult .w64) (.var 0) (.imm 16) (.jnz (.var 0) (.let2 (.mul .w64) (.var 1) (.imm 4) (.let2 (.add
  .w64) (.var 3) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.add .w64) (.var 3) (.imm
  1) (.jump 0 [(.var 0)]))))) (.ret [])))] (.jump 0 [(.imm 0)]))))))] (.jump 0 [(.imm 0)]))))))]
  (.jump 0 [(.imm 0)]))))))))] (.let2 (.add .w64) (.var 22) (.imm 40) (.load 8 (.var 0) (.let2
  (.cmp .ugt .w64) (.var 0) (.imm 0) (.jnz (.var 0) (.let1 (.sext .w32 .w64) (.imm 0) (.let2 (.mul
  .w64) (.var 0) (.imm 4) (.let2 (.add .w64) (.var 5) (.var 0) (.store 4 (.imm 0) (.var 0) (.jump
  0 []))))) (.jump 0 []))))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))
theorem okLeaf_104 : UTblOkAt vibesatHostModule vibesatSigs 0 104 (.leaf uf_104) :=
  okLeaf_of_get 104 uf_104 ⟨rfl, by t_kernel_rfl⟩

@[expose] noncomputable def uf_105 : UFlat :=
  (.let2 (.add .w64) (.var 0) (.imm 768) (.load 8 (.var 0) (.let2 (.add .w64) (.var 2) (.imm 72)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 4) (.imm 224) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 6) (.imm 392) (.load 8 (.var 0) (.let2 (.add .w64) (.var 8) (.imm 400) (.load 8 (.var 0)
  (.let2 (.add .w64) (.var 10) (.imm 888) (.load 8 (.var 0) (.let2 (.add .w64) (.var 12) (.imm
  800) (.load 8 (.var 0) (.let2 (.add .w64) (.var 14) (.imm 80) (.load 8 (.var 0) (.let2 (.add
  .w64) (.var 16) (.imm 88) (.load 8 (.var 0) (.let2 (.add .w64) (.var 18) (.imm 200) (.load 8
  (.var 0) (.let2 (.add .w64) (.var 20) (.imm 208) (.load 8 (.var 0) (.let2 (.add .w64) (.var 22)
  (.imm 368) (.load 8 (.var 0) (.let2 (.add .w64) (.var 24) (.imm 376) (.load 8 (.var 0) (.let2
  (.add .w64) (.var 26) (.imm 384) (.load 8 (.var 0) (.let2 (.add .w64) (.var 28) (.imm 832)
  (.load 8 (.var 0) (.let2 (.add .w64) (.var 30) (.imm 840) (.load 8 (.var 0) (.let2 (.add .w64)
  (.var 32) (.imm 216) (.load 8 (.var 0) (.let2 (.add .w64) (.var 34) (.imm 824) (.load 8 (.var 0)
  (.group [(.let2 (.cmp .ult .w64) (.var 0) (.var 35) (.jnz (.var 0) (.let2 (.add .w64) (.var 34)
  (.var 1) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 3) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 5) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 7) (.let1 (.trunc .w8) (.imm 0) (.store 1 (.var 0) (.var 1) (.let2 (.add .w64) (.var 34)
  (.var 9) (.let1 (.trunc .w8) (.imm 1) (.store 1 (.var 0) (.var 1) (.let2 (.mul .w64) (.var 11)
  (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64)
  (.var 13) (.imm 4) (.let2 (.add .w64) (.var 33) (.var 0) (.store 4 (.imm 4294967295) (.var 0)
  (.let2 (.mul .w64) (.var 15) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4 (.imm 0)
  (.var 0) (.let2 (.mul .w64) (.var 17) (.imm 4) (.let2 (.add .w64) (.var 23) (.var 0) (.store 4
  (.imm 4294967295) (.var 0) (.let2 (.mul .w64) (.var 19) (.imm 8) (.let2 (.add .w64) (.var 23)
  (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 21) (.imm 8) (.let2 (.add .w64)
  (.var 23) (.var 0) (.store 8 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 23) (.imm 4) (.let2
  (.add .w64) (.var 47) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 25) (.imm 4)
  (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 27)
  (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.let2 (.mul
  .w64) (.var 29) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm 4294967295) (.var
  0) (.let2 (.mul .w64) (.var 31) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0) (.store 4 (.imm
  4294967295) (.var 0) (.let2 (.mul .w64) (.var 33) (.imm 4) (.let2 (.add .w64) (.var 43) (.var 0)
  (.store 4 (.imm 0) (.var 0) (.let2 (.add .w64) (.var 35) (.imm 1) (.jump 0 [(.var
  0)]))))))))))))))))))))))))))))))))))))))))))))))))))))) (.let2 (.mul .w64) (.var 36) (.imm 4)
  (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 0) (.var 0) (.let2 (.mul .w64) (.var 38)
  (.imm 4) (.let2 (.add .w64) (.var 9) (.var 0) (.store 4 (.imm 4294967295) (.var 0) (.ret
  [])))))))))] (.jump 0 [(.imm 0)]))))))))))))))))))))))))))))))))))))))
theorem okLeaf_105 : UTblOkAt vibesatHostModule vibesatSigs 0 105 (.leaf uf_105) :=
  okLeaf_of_get 105 uf_105 ⟨rfl, by t_kernel_rfl⟩

end
end LeanQbe.T.Examples.Vibesat.NvVxg1
