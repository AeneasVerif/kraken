module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_vivify_commit", ["kissat_propagate_ignore", "kissat_vivify_unreason",
      "kissat_vivify_best_watch_slice"]),
  ("kissat_vivify_mark_garbage", ["kissat_vivify_unreason"]),
  ("kissat_vivify_deduce", ["kissat_vivify_subsumes_clause", "kissat_vivify_subsumes_binary"]),
  ("kissat_vivify_instantiate", ["kissat_propagate_ignore", "kissat_assign",
      "kissat_vivify_unreason", "kissat_vivify_best_watch_slice"]),
  ("kissat_vivify_sort_by_counts", ["kissat_vivify_sift_counts"]),
  ("kissat_vivify_clause", ["kissat_propagate_ignore", "kissat_assign",
      "kissat_vivify_best_implied"]),
  ("kissat_vivify_collect", ["kissat_vivify_tier_match", "kissat_arena_next"]),
  ("kissat_vivify_tier", ["kissat_propagate_ignore", "kissat_get_watermark"]),
  ("kissat_vivify", ["kissat_get_watermark", "kissat_delaying", "kissat_sync_tier_limits",
      "kissat_reduce_delay", "kissat_bump_delay"])
]

@[expose] def sigs_kissat_vivify_unreason : List SigEntry := [("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_vivify_simplify : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_vivify_commit : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_vivify_mark_garbage : List SigEntry := sigs_kissat_vivify_unreason

@[expose] def sigs_kissat_vivify_deduce : List SigEntry :=
  [("kissat_recompute_and_promote", [i64, i32], [])]

@[expose] def sigs_kissat_vivify_reestablish : List SigEntry := sigs_kissat_vivify_unreason

@[expose] def sigs_kissat_vivify_instantiate : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_vivify_finish : List SigEntry :=
  [("kissat_vivify_deduce", [i64, i32, i32, i32], [i32]),
   ("kissat_vivify_commit", [i64, i32, i32, i32], [i64]),
   ("kissat_vivify_reestablish", [i64, i32], []),
   ("kissat_vivify_mark_garbage", [i64, i32], []),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_vivify_instantiate", [i64, i32, i32], [i64]),
   ("kissat_mark_added_literal", [i64, i32], [])]

@[expose] def sigs_kissat_vivify_clause : List SigEntry :=
  [("kissat_vivify_mark_garbage", [i64, i32], []),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_vivify_sort_by_counts", [i64, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64]),
   ("kissat_vivify_finish", [i64, i32, i32, .bool, i32, .bool], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_vivify_collect : List SigEntry :=
  [("kissat_vivify_simplify", [i64, i32], [i64])]

@[expose] def sigs_kissat_vivify_sort_sift : List SigEntry :=
  [("kissat_vivify_sort_by_counts", [i64, i32], [])]

@[expose] def sigs_kissat_vivify_tier : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_vivify_collect", [i64, i64], [i64]),
   ("kissat_vivify_sort_schedule", [i64, i64], []),
   ("kissat_vivify_sort_sift", [i64, i64, i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_vivify_clause", [i64, i32], [i64]),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_vivify : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_get_tier1_limit", [i64, .bool], [i64]),
   ("kissat_get_tier2_limit", [i64, .bool], [i64]),
   ("kissat_tiers_init", [i64], []),
   ("kissat_vivify_tier", [i64, i64, i64, i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_new_binary_clause_impl", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_get_tier1_limit", [i64, .bool], [i64]),
   ("kissat_get_tier2_limit", [i64, .bool], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Vivify
