/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlan

/-!
# Kissat Pure-Data Inline Plans — Shard 2 (`16` Subsystems)

Coalesced pure-data `InlPlan` and signature oracle tables for Kissat subsystems
`Backbone` through `Search` (exact per-subsystem namespaces preserved verbatim).
-/

set_option autoImplicit false

public section
namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_backbone_propagate", ["kissat_add_ticks"]),
  ("kissat_backbone_round", ["kissat_backbone_backtrack"]),
  ("kissat_binary_clauses_backbone", ["kissat_get_watermark4", "kissat_set_watermark4"])
]

@[expose] def ext_kissat_backbone_propagate : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_backbone_round : List SigEntry :=
  [("kissat_backbone_propagate", [i64, i64, .bool], [.bool]),
   ("kissat_backbone_analyze", [i64, i32, i32, i64], [i32])]

@[expose] def sigs_kissat_binary_clauses_backbone : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_schedule_backbone_candidates", [i64], [i64]),
   ("kissat_backbone_round", [i64, i64, .bool], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_keep_backbone_candidates", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Backbone

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_transitive_reduce_literal", ["kissat_add_ticks", "kissat_remove_binary_watch"]),
  ("kissat_transitive_sort_candidates", ["kissat_transitive_less"]),
  ("kissat_transitive_reduction", ["kissat_defrag_vectors"])
]

@[expose] def sigs_kissat_transitive_reduce_literal : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_transitive_reduction : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_prioritize_binaries", [i64], [.bool]),
   ("kissat_transitive_sort_candidates", [i64, i64], []),
   ("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_prioritize_binaries", [i64], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_determine_representatives", ["kissat_tarjan_pop_scc"]),
  ("kissat_substitute_eliminate_vars", ["kissat_weaken_binary"]),
  ("kissat_substitute_binaries", ["kissat_defrag_vectors"]),
  ("kissat_substitute_clauses", ["kissat_arena_next"]),
  ("kissat_substitute", ["kissat_get_watermark4", "kissat_set_watermark4",
      "kissat_get_watermark", "f64u_to_u64"])
]

@[expose] def sigs_kissat_substitute_eliminate_vars : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], [])]

@[expose] def sigs_kissat_substitute_binaries : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_substitute_clauses : List SigEntry :=
  [("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_substitute : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_tiers_init", [i64], []),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_determine_representatives", [i64], [i64]),
   ("kissat_substitute_eliminate_vars", [i64, i64], [.bool]),
   ("kissat_substitute_binaries", [i64], [.bool]),
   ("kissat_substitute_clauses", [i64], [.bool]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_tiers_init", [i64], []),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Dense

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_enter_dense_mode_opts", ["kissat_sparse_collect", "kissat_flush_binary_watches",
      "kissat_arena_next"]),
  ("kissat_resume_sparse_nosort", ["kissat_flush_large_connected"]),
  ("kissat_resume_sparse_mode", ["kissat_flush_large_connected"]),
  ("kissat_dense_propagate_literal", ["kissat_dec_clause_count"]),
  ("kissat_dense_flush_units", ["kissat_dense_propagate", "kissat_dec_clause_count"])
]

@[expose] def sigs_kissat_enter_dense_mode_opts : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs_kissat_enter_dense_mode_extended : List SigEntry :=
  [("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool])]

@[expose] def sigs_kissat_enter_dense_mode_cong : List SigEntry :=
  sigs_kissat_enter_dense_mode_extended

@[expose] def sigs_kissat_enter_dense_mode : List SigEntry := sigs_kissat_enter_dense_mode_extended

@[expose] def sigs_kissat_resume_sparse_nosort : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_resume_sparse_mode : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_elim_large_clauses", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_dense_propagate_literal : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_dense_propagate : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_dense_flush_units : List SigEntry := sigs_kissat_dense_propagate

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_elim_large_clauses", [i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Dense

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_congruence_merge", ["kissat_new_binary_clause", "kissat_congruence_find"]),
  ("kissat_congruence_mark_trail", ["kissat_congruence_find"]),
  ("kissat_congruence_unit_fold", ["kissat_dense_propagate", "kissat_congruence_mark_trail"]),
  ("kissat_congruence_equiv_fold", ["kissat_congruence_find", "kissat_congruence_mark_trail"]),
  ("kissat_congruence_eval_equiv", ["kissat_congruence_find", "kissat_congruence_enqueue_var"]),
  ("kissat_congruence_extract_xor_k", ["kissat_congruence_emit_xor4", "kissat_sort_u32"]),
  ("kissat_congruence_try_xor_ite", ["kissat_congruence_emit_xor"]),
  ("kissat_congruence_match_binary", ["kissat_has_binary"]),
  ("kissat_congruence_extract_binaries", ["kissat_new_binary_clause", "kissat_arena_next",
      "kissat_has_binary", "kissat_congruence_match_binary"]),
  ("kissat_congruence_find_units_equivs", ["kissat_sort_u32"]),
  ("kissat_congruence_extract_gates", ["kissat_arena_next"]),
  ("kissat_congruence_match_and", ["kissat_congruence_find"]),
  ("kissat_congruence_match_xor", ["kissat_congruence_find", "kissat_sort_u32"]),
  ("kissat_congruence_eval_gate", ["kissat_new_binary_clause", "kissat_dense_propagate",
      "kissat_sort_u32"]),
  ("kissat_congruence_worklist_merge", ["kissat_congruence_find"]),
  ("kissat_congruence_forward_subsume", ["kissat_congruence_find", "kissat_dense_propagate",
      "kissat_arena_next"]),
  ("kissat_congruence_u64_sort", ["kissat_congruence_u64_sift"]),
  ("kissat_congruence_copy_condbin", ["kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_condeq", ["kissat_congruence_bsearch_u64",
      "kissat_congruence_u64_sort"]),
  ("kissat_congruence_extract_ites", ["kissat_arena_next"]),
  ("kissat_congruence", ["kissat_flush_binary_watches", "kissat_defrag_vectors",
      "kissat_congruence_find", "kissat_dense_propagate", "kissat_arena_next"])
]

@[expose] def sigs_kissat_congruence_merge : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_unit_fold : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_equiv_fold : List SigEntry :=
  [("kissat_congruence_merge", [i64, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_eval_equiv : List SigEntry :=
  [("kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_extract_xor_k : List SigEntry :=
  [("kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool])]

@[expose] def sigs_kissat_congruence_try_xor_ite : List SigEntry :=
  sigs_kissat_congruence_extract_xor_k

@[expose] def sigs_kissat_congruence_sort_lex_pairs : List SigEntry :=
  [("kissat_congruence_sift_lex_pairs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_congruence_extract_binaries : List SigEntry :=
  [("kissat_congruence_count_binaries", [i64], []),
   ("kissat_sort_binary_watches", [i64], []),
   ("kissat_congruence_sort_lex_pairs", [i64, i64], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_congruence_find_units_equivs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64]),
   ("kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64])]

@[expose] def sigs_kissat_congruence_extract_gates : List SigEntry :=
  [("kissat_congruence_count_binaries", [i64], []),
   ("kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64]),
   ("kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64]),
   ("kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs_kissat_congruence_eval_gate : List SigEntry :=
  [("kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], []),
   ("kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64]),
   ("kissat_congruence_unit_fold", [i64, i32, i32], [i64]),
   ("kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32]),
   ("kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_worklist_extract : List SigEntry :=
  [("kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64], [i64])]

@[expose] def sigs_kissat_congruence_worklist_merge : List SigEntry :=
  sigs_kissat_congruence_worklist_extract

@[expose] def sigs_kissat_congruence_sort_pairs : List SigEntry :=
  [("kissat_congruence_sift_pairs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_congruence_forward_subsume : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_congruence_sort_pairs", [i64, i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence_extract_ites : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64]),
   ("kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64]),
   ("kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32])]

@[expose] def sigs_kissat_cong_restore_bins : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_congruence : List SigEntry :=
  [("kissat_congruence_extract_binaries", [i64, i64], [i64]),
   ("kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64]),
   ("kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32]),
   ("kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_congruence_find_units_equivs", [i64, i64], [i64]),
   ("kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_cong_save_clear_bins", [i64, i64, i64], [i64]),
   ("kissat_congruence_forward_subsume", [i64, i64], [i64]),
   ("kissat_cong_restore_bins", [i64, i64, i64], []),
   ("kissat_flush_binary_watches_impl", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_sort_binary_watches", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Congruence

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kitten_init", ["kitten_max_vars"]),
  ("kitten_assign", ["kitten_add_ticks"]),
  ("kitten_add_clause", ["kitten_max_vars", "kitten_add_ticks"]),
  ("kitten_analyze", ["kitten_add_ticks"]),
  ("kitten_compute_failing_cid", ["kitten_add_ticks"]),
  ("kitten_save_core_to_top", ["kitten_max_vars"]),
  ("kitten_solve", ["kitten_max_vars"]),
  ("kitten_flip_literal", ["kitten_max_vars", "kitten_add_ticks"])
]

@[expose] def sigs_kitten_add_clause : List SigEntry :=
  [("kitten_watch_clause", [i64, i32, i32, i32], [])]

@[expose] def sigs_kitten_propagate : List SigEntry := [("kitten_assign", [i64, i32, i32], [])]

@[expose] def sigs_kitten_analyze : List SigEntry :=
  [("kitten_analyze_clause", [i64, i32, i32], []),
   ("kitten_move_to_front", [i64, i32], []),
   ("kitten_backtrack", [i64, i32], []),
   ("kitten_watch_clause", [i64, i32, i32, i32], []),
   ("kitten_assign", [i64, i32, i32], [])]

@[expose] def sigs_kitten_solve : List SigEntry :=
  [("kitten_assign", [i64, i32, i32], []),
   ("kitten_record_inconsistent_cid", [i64, i32], [i32]),
   ("kitten_propagate", [i64], [i32]),
   ("kitten_compute_failing_cid", [i64, i32], [i32]),
   ("kitten_analyze", [i64, i32], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Kitten

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_sweep_apply_core", ["kitten_max_vars"]),
  ("kissat_sweep_add_imported_clause", ["kitten_max_vars"]),
  ("kissat_sweep_add_cone", ["kitten_max_vars", "kissat_arena_next"]),
  ("kissat_sweep_refine_signatures", ["kitten_max_vars"]),
  ("kissat_sweep_randomize_phases", ["kitten_max_vars"]),
  ("kissat_sweep_simulate", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_refine_partition_stack", ["kitten_max_vars"]),
  ("kissat_sweep_backbone_units", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_substitute_literal", ["kitten_max_vars"]),
  ("kissat_sweep_equivalence_classes", ["kissat_sweep_solve", "kitten_max_vars"]),
  ("kissat_sweep_variable", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate"]),
  ("kissat_sweep_collect_candidates", ["kissat_count_occurrences"]),
  ("kissat_sweep_variables", ["kitten_max_vars", "kissat_congruence_find",
      "kissat_dense_propagate", "kissat_sweep_next_scheduled", "kissat_sweep_schedule_outer",
      "kissat_count_occurrences"]),
  ("kissat_sweep", ["kitten_max_vars"])
]

@[expose] def sigs_kissat_sweep_apply_core : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_add_imported_clause : List SigEntry :=
  [("kitten_add_clause", [i64, i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_add_cone : List SigEntry :=
  [("kitten_init", [i64, i32], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_sweep_add_imported_clause", [i64, i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_solve : List SigEntry :=
  [("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64])]

@[expose] def sigs_kissat_sweep_simulate : List SigEntry :=
  [("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kissat_sweep_refine_signatures", [i64, i32, i32], [])]

@[expose] def sigs_kissat_sweep_backbone_units : List SigEntry :=
  [("kitten_flip_literal", [i64, i32], [.bool]),
   ("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32])]

@[expose] def sigs_kissat_sweep_substitute_arena : List SigEntry :=
  [("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_substitute_literal : List SigEntry :=
  [("kissat_sweep_substitute_arena", [i64, i32, i32, i32], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_sweep_equivalence_classes : List SigEntry :=
  [("kitten_flip_literal", [i64, i32], [.bool]),
   ("kissat_sweep_randomize_phases", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool]),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_sweep_substitute_literal", [i64, i32, i32], [.bool]),
   ("kissat_sweep_refine_partition_stack", [i64, i32, i32], [i32])]

@[expose] def sigs_kissat_sweep_variable : List SigEntry :=
  [("kissat_sweep_add_cone", [i64, i32], [i64]),
   ("kissat_sweep_simulate", [i64, i32, i64], [i32]),
   ("kissat_sweep_backbone_units", [i64, i32, i32, i64], [i64]),
   ("kissat_sweep_equivalence_classes", [i64, i32, i32, i64], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_sweep_apply_core", [i64, i32, i32], [.bool])]

@[expose] def sigs_kissat_sweep_variables : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_sweep_schedule_inner", [i64, i32], []),
   ("kissat_sweep_collect_candidates", [i64], [i32]),
   ("kissat_sweep_variable", [i64, i32, i64], [i64])]

@[expose] def sigs_kissat_sweep : List SigEntry :=
  [("kissat_sweep_variables", [i64, i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_init", [i64, i32], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kitten_solve", [i64, i64], [i64]),
   ("kitten_flip_literal", [i64, i32], [.bool]),
   ("kitten_save_core_to_top", [i64, i32], [i32]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Sweep

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Forward

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_forward_reconnect_irredundant", ["kissat_forward_flush_large",
      "kissat_dec_clause_count", "kissat_arena_next"]),
  ("kissat_forward_scan_literal", ["kissat_dec_clause_count"]),
  ("kissat_forward_check_clause", ["kissat_new_binary_clause", "kissat_dec_clause_count"]),
  ("kissat_forward_collect_and_sort", ["kissat_dec_clause_count", "kissat_arena_next"]),
  ("kissat_forward_subsume_during_elimination", ["kissat_forward_flush_large",
      "kissat_arena_next"])
]

@[expose] def sigs_kissat_remove_duplicated_binaries : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_forward_flush_large : List SigEntry :=
  [("kissat_factor_flush_large", [i64], [])]

@[expose] def sigs_kissat_forward_reconnect_irredundant : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_forward_scan_literal : List (SigEntry × Nat) :=
  [(("kissat_forward_mark_removed_clause", [i64, i32], []), 0)]

@[expose] def sigs_kissat_forward_check_clause : List SigEntry :=
  [("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_forward_scan_literal", [i64, i32, i32, i32, .bool], [i32]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_dense_flush_units", [i64], [.bool])]

@[expose] def sigs_kissat_forward_connect_subsumer : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_forward_collect_and_sort : List (SigEntry × Nat) :=
  ext_kissat_forward_scan_literal

@[expose] def sigs_kissat_forward_subsume_during_elimination : List SigEntry :=
  [("kissat_remove_duplicated_binaries", [i64], [.bool]),
   ("kissat_dense_flush_units", [i64], [.bool]),
   ("kissat_forward_collect_and_sort", [i64], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_check_clause", [i64, i32], [.bool]),
   ("kissat_forward_connect_subsumer", [i64, i32], []),
   ("kissat_forward_reconnect_irredundant", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_forward_mark_removed_clause", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_dense_flush_units", [i64], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Forward

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Gates

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_eliminate_variable_score", ["kissat_count_watches"]),
  ("kissat_elim_heap_push", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_bve_elim_clause", ["kissat_dec_clause_count"])
]

@[expose] def ext_kissat_eliminate_variable_score : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64s_add", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_elim_heap_push : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 112)]

@[expose] def sigs_kissat_bve_elim_clause : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_find_and_gate : List SigEntry :=
  [("kissat_bve_elim_clause", [i64, i32, i32], [])]

@[expose] def sigs_kissat_bve_get_ternary_clause : List SigEntry := sigs_kissat_find_and_gate

@[expose] def sigs_kissat_match_ternary_clause : List SigEntry := sigs_kissat_find_and_gate

@[expose] def sigs_kissat_find_ite_gate_side : List SigEntry :=
  [("kissat_bve_get_ternary_clause", [i64, i32, i32, i32], [.bool]),
   ("kissat_match_ternary_clause", [i64, i32, i32, i32, i32, i32], [i32])]

@[expose] def ext : List (SigEntry × Nat) := ext_kissat_eliminate_variable_score

end LeanQbe.T.Examples.Kissat.Build.Oracle.Gates

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Definition

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_def_certify_unit", ["kitten_max_vars"]),
  ("kissat_def_kitten_assign", ["kissat_def_kitten_add_ticks"]),
  ("kissat_def_kitten_propagate", ["kissat_def_kitten_add_ticks", "kissat_def_kitten_assign"]),
  ("kissat_def_kitten_analyze", ["kissat_def_kitten_add_ticks", "kissat_def_kitten_mtf"]),
  ("kissat_def_kitten_shrink_and_shuffle", ["kissat_def_pick_random"]),
  ("kissat_def_kitten_extract_and_solve", ["kissat_def_kitten_max_vars"]),
  ("kissat_find_definition_dir", ["kissat_def_kitten_max_vars"]),
  ("kissat_find_gates_dir", ["kissat_find_definition_dir"])
]

@[expose] def sigs_kissat_def_certify_unit : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kitten_init", [i64, i32], []),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_solve", [i64, i64], [i64])]

@[expose] def sigs_kissat_def_kitten_analyze : List SigEntry :=
  [("kissat_def_kitten_analyze_clause", [i64, i32, i32], []),
   ("kissat_def_kitten_backtrack", [i64, i32], []),
   ("kissat_def_kitten_watch", [i64, i32, i32, i32, i32], [])]

@[expose] def sigs_kissat_def_kitten_solve : List SigEntry :=
  [("kissat_def_kitten_backtrack", [i64, i32], []),
   ("kissat_def_kitten_propagate", [i64], [i32]),
   ("kissat_def_kitten_analyze", [i64, i32], [.bool])]

@[expose] def sigs_kissat_def_kitten_shrink_and_shuffle : List SigEntry :=
  [("kissat_def_kitten_watch", [i64, i32, i32, i32, i32], []),
   ("kissat_def_kitten_solve", [i64, i32], [i64]),
   ("kissat_def_kitten_core", [i64], [])]

@[expose] def sigs_kissat_def_kitten_extract_and_solve : List SigEntry :=
  sigs_kissat_def_kitten_shrink_and_shuffle

@[expose] def sigs_kissat_find_definition_dir : List SigEntry :=
  [("kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64]),
   ("kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool]),
   ("kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_find_gates_dir : List SigEntry :=
  [("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
   ("kissat_find_and_gate", [i64, i32, i32, i32], [.bool]),
   ("kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool]),
   ("kissat_find_definition_dir", [i64, i32, i32, i32, .bool], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kitten_init", [i64, i32], []),
   ("kitten_add_clause", [i64, i64, i32], [.bool]),
   ("kitten_solve", [i64, i64], [i64]),
   ("kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool]),
   ("kissat_find_and_gate", [i64, i32, i32, i32], [.bool]),
   ("kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Definition

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_elim_heap_update", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_generate_resolvent_pair_lit", ["kissat_dec_clause_count"]),
  ("kissat_bve_flush_units_while_connected", ["kissat_dense_propagate",
      "kissat_dec_clause_count"]),
  ("kissat_bve_collect_occurrences", ["kissat_remove_binary_watch"]),
  ("kissat_bve_weaken_clauses", ["kissat_dec_clause_count", "kissat_weaken_binary"]),
  ("kissat_bve_commit_resolvents", ["kissat_new_binary_clause", "kissat_allocate_clause"]),
  ("kissat_bve_weaken_unit", ["kissat_dec_clause_count"]),
  ("kissat_eliminate_variable", ["kissat_defrag_vectors", "kissat_bve_extend_need",
      "kissat_dec_clause_count", "kissat_remove_binary_watch"]),
  ("kissat_elim_heap_pop", ["kissat_elim_heap_down"]),
  ("kissat_eliminate_variables", ["kissat_flush_large_connected"]),
  ("kissat_eliminate", ["kissat_enter_dense_mode_extended", "f64u_to_u64",
      "kissat_has_elim_candidates", "kissat_elim_delta_ticks", "kissat_classify"])
]

@[expose] def ext_kissat_elim_heap_update : List (SigEntry × Nat) :=
  [(("kissat_eliminate_variable_score", [i64, i32], [i64]), 112)]

@[expose] def sigs_kissat_generate_resolvent_pair_lit : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_bve_flush_units_while_connected : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64])]

@[expose] def sigs_kissat_bve_collect_occurrences : List SigEntry :=
  sigs_kissat_generate_resolvent_pair_lit

@[expose] def sigs_kissat_bve_weaken_clauses : List SigEntry :=
  [("kissat_weaken_clause", [i64, i32, i32], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_delete_binary", [i64, i32, i32], [])]

@[expose] def sigs_kissat_bve_commit_resolvents : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_elim_heap_update", [i64, i64, i32], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_bve_weaken_unit : List SigEntry :=
  [("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_delete_binary", [i64, i32, i32], [])]

@[expose] def sigs_kissat_eliminate_variable : List SigEntry :=
  [("kissat_bve_collect_occurrences", [i64, i32, i64, i32], [i32]),
   ("kissat_find_gates_dir", [i64, i32, i32, i32, .bool], []),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_generate_resolvent_pair_lit", [i64, i32, i32, i32], [i32]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_bve_commit_resolvents", [i64, i64, i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_bve_weaken_clauses", [i64, i32, i32, i32], [.bool]),
   ("kissat_bve_weaken_unit", [i64, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_eliminate_variables : List SigEntry :=
  [("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_bve_flush_units_while_connected", [i64, .bool], [.bool]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_elim_heap_pop", [i64, i64], [i32]),
   ("kissat_eliminate_variable", [i64, i32], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_dense_collect", [i64], [])]

@[expose] def sigs_kissat_eliminate : List SigEntry :=
  [("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_eliminate_variables", [i64, i64], [i64]),
   ("kissat_resume_sparse_mode", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_scale_delta", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_eliminate_variable_score", [i64, i32], [i64]),
   ("kissat_elim_heap_push", [i64, i64, i32], [i64]),
   ("kissat_dense_propagate_literal", [i64, i32], [.bool]),
   ("kissat_weaken_clause", [i64, i32, i32], [.bool]),
   ("kissat_delete_binary", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_find_gates_dir", [i64, i32, i32, i32, .bool], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_forward_subsume_during_elimination", [i64, i64], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_dense_collect", [i64], []),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_resume_sparse_mode", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_scale_delta", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Eliminate

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Factor

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_factor_connect_clauses", ["kissat_factor_count_literal_degree",
      "kissat_arena_next"]),
  ("kissat_factor_scan_candidates", ["kissat_factor_clause_lines", "kissat_arena_next"]),
  ("kissat_factor_filter_row", ["kissat_factor_clause_lines", "kissat_factor_match_large"]),
  ("kissat_factor_commit", ["kissat_defrag_vectors", "kissat_factor_steps_cap",
      "kissat_fill_u64", "kissat_allocate_clause"]),
  ("kissat_factor_try_literal", ["kissat_factor_steps_cap", "kissat_factor_pick_candidate"]),
  ("kissat_factor_update_literal", ["kissat_factor_count_literal_degree",
      "kissat_factor_heap_up", "kissat_factor_heap_down"]),
  ("kissat_factor", ["kissat_factor_steps_cap", "kissat_ext_set64", "kissat_ext_get64",
      "kissat_factor_heap_up", "kissat_factor_heap_down"])
]

@[expose] def sigs_kissat_factor_connect_clauses : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_factor_commit : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_init_fresh_variable", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_factor_unwatch_large", [i64, i32, i32], [])]

@[expose] def sigs_kissat_factor_try_literal : List SigEntry :=
  [("kissat_factor_scan_candidates", [i64, i32, i32, i64], [i32]),
   ("kissat_factor_filter_row", [i64, i32, i32, i32, i32, i32], [i32]),
   ("kissat_factor_commit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_factor : List SigEntry :=
  [("kissat_factor_connect_clauses", [i64], []),
   ("kissat_factor_try_literal", [i64, i32, i64], [.bool]),
   ("kissat_factor_update_literal", [i64, i64, i64, i64, i64, i64], [i32]),
   ("kissat_bubble_down", [i64, i32], []),
   ("kissat_factor_flush_large", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_init_fresh_variable", [i64, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_factor_unwatch_large", [i64, i32, i32], []),
   ("kissat_bubble_down", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Factor

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reorder_impl", ["kissat_rescale_scores", "kissat_arena_next", "kissat_bubble_up",
      "f64u_add", "kissat_reorder_sift"])
]

@[expose] def sigs_kissat_reorder_impl : List SigEntry :=
  [("f64u_add_slow", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_move_to_front", [i64, i32], []),
   ("kissat_rescale_scores_impl", [i64], [])]

@[expose] def sigs_kissat_reorder : List SigEntry := [("kissat_reorder_impl", [i64], [i64])]

@[expose] def sigs : List SigEntry := sigs_kissat_reorder_impl

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Probe

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_probe_delta_ticks", ["kissat_get_watermark"]),
  ("kissat_probe", ["kissat_enter_dense_mode", "kissat_enter_dense_mode_cong",
      "kissat_enter_dense_mode_extended", "kissat_ext_get64", "kissat_get_watermark",
      "kissat_delaying", "kissat_reduce_delay", "kissat_bump_delay"])
]

@[expose] def ext_kissat_probe_delta_ticks : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_probe : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64]),
   ("kissat_probe_delta_ticks", [i64, .bool], [i64]),
   ("kissat_tiers_init", [i64], []),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_congruence", [i64, i64], [i64]),
   ("kissat_resume_sparse_nosort", [i64], [i64]),
   ("kissat_substitute", [i64], [i64]),
   ("kissat_binary_clauses_backbone", [i64, i64], [i64]),
   ("kissat_vivify", [i64], [i64]),
   ("kissat_sweep", [i64, i64, i64], [i64]),
   ("kissat_transitive_reduction", [i64, i64], [i64]),
   ("kissat_factor", [i64, i64], [i64]),
   ("kissat_classify", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_to_u64", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_congruence", [i64, i64], [i64]),
   ("kissat_resume_sparse_nosort", [i64], [i64]),
   ("kissat_substitute", [i64], [i64]),
   ("kissat_binary_clauses_backbone", [i64, i64], [i64]),
   ("kissat_vivify", [i64], [i64]),
   ("kissat_sweep", [i64, i64, i64], [i64]),
   ("kissat_transitive_reduction", [i64, i64], [i64]),
   ("kissat_factor", [i64, i64], [i64]),
   ("kissat_classify", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_to_u64", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Probe

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Walk

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_walk_enter_dense", ["kissat_forward_flush_large", "kissat_flush_binary_watches"]),
  ("kissat_walk_fit_cbval", ["f64u_add"]),
  ("kissat_walk_effort", ["kissat_get_watermark"]),
  ("kissat_walk_collect_clauses", ["kissat_arena_next"]),
  ("kissat_walk_pick_literal", ["f64u_add"]),
  ("kissat_walk_run", ["kissat_walk_save_minimum"]),
  ("kissat_warmup", ["kissat_assign"]),
  ("kissat_rephase", ["kissat_walk", "f64u_to_u64"])
]

@[expose] def sigs_kissat_walk_enter_dense : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def ext_kissat_walk_fit_cbval : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_walk_effort : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_walk_pick_literal : List SigEntry :=
  [("kissat_walk_break_value", [i64, i32, i64], [i32]),
   ("f64u_add_slow", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64])]

@[expose] def sigs_kissat_walk_run : List SigEntry :=
  [("kissat_walk_enter_dense", [i64], []),
   ("kissat_walk_init_values", [i64], []),
   ("kissat_walk_collect_clauses", [i64], [i64]),
   ("kissat_walk_fit_cbval", [i64, i64, i64], [i64]),
   ("kissat_walk_connect_occurrences", [i64, i64], [i64]),
   ("kissat_walk_effort", [i64, i64], [i64]),
   ("kissat_walk_pick_literal", [i64, i32, i64], [i64]),
   ("kissat_walk_flip_literal", [i64, i32, i64, i64], [i64]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_warmup : List SigEntry :=
  [("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_beyond_conflicts", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_walk : List SigEntry :=
  [("kissat_warmup", [i64], []),
   ("kissat_walk_run", [i64], [])]

@[expose] def sigs_kissat_rephase : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_warmup", [i64], []),
   ("kissat_walk_run", [i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_add_slow", [i64, i64], [i64]),
   ("kissat_tiers_init", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_beyond_conflicts", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_nlogpown", [i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Walk

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Search

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_preprocess", ["kissat_sparse_collect"]),
  ("kissat_simplify", ["kissat_has_elim_candidates"]),
  ("kissat_search", ["kissat_reorder", "kissat_has_elim_candidates", "kissat_classify",
      "kissat_restarting"]),
  ("kissat_solve_bytes_seeded", ["kissat_parse_dimacs_body", "kissat_extend"])
]

@[expose] def sigs_kissat_preprocess : List SigEntry :=
  [("kissat_lucky", [i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64]),
   ("kissat_probe", [i64, .bool], [i64])]

@[expose] def sigs_kissat_simplify : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_probe", [i64, .bool], [i64]),
   ("kissat_eliminate", [i64, .bool], [i64])]

@[expose] def sigs_kissat_search : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64]),
   ("kissat_lucky", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_restart", [i64], []),
   ("kissat_reorder_impl", [i64], [i64]),
   ("kissat_rephase", [i64], []),
   ("kissat_simplify", [i64, .bool, .bool], [i64]),
   ("kissat_decide", [i64], [i64]),
   ("kissat_switch_search_mode", [i64], []),
   ("kissat_analyze", [i64], [i64])]

@[expose] def sigs_kissat_solve_bytes_seeded : List SigEntry :=
  [("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]),
   ("kissat_parse_dimacs_body_impl", [i64, i64], [i64]),
   ("kissat_preprocess", [i64], [i64]),
   ("kissat_search", [i64], [i64]),
   ("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], []),
   ("kissat_check_model", [i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs_kissat_solve_bytes : List SigEntry :=
  [("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_lucky", [i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_scale_delta_probe", [i64, i64], [i64]),
   ("kissat_probe", [i64, .bool], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_eliminate", [i64, .bool], [i64]),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_restart", [i64], []),
   ("kissat_reorder_impl", [i64], [i64]),
   ("kissat_rephase", [i64], []),
   ("kissat_decide", [i64], [i64]),
   ("kissat_switch_search_mode", [i64], []),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]),
   ("kissat_parse_dimacs_body_impl", [i64, i64], [i64]),
   ("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], []),
   ("kissat_check_model", [i64, i64, i64, i64, i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Search
