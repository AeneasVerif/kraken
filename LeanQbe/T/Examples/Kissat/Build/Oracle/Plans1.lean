/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlinePlan

/-!
# Kissat Pure-Data Inline Plans — Shard 1 (`25` Subsystems)

Coalesced pure-data `InlPlan` and signature oracle tables for Kissat subsystems
`Float64` through `Vivify` (exact per-subsystem namespaces preserved verbatim).
-/

set_option autoImplicit false

public section
namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Float64

open LeanQbe.T

@[expose] def plan : InlPlan := [("f64s_add", ["f64u_add"]), ("f64u_log10_u64", ["u64_mul128"])]

@[expose] def ext_f64u_round_pack : List (SigEntry × Nat) := [(("f64u_msb64", [i64], [i64]), 0)]

@[expose] def ext_f64u_add_slow : List (SigEntry × Nat) :=
  [(("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def ext_f64u_add : List (SigEntry × Nat) := [(("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_f64u_sub : List (SigEntry × Nat) := ext_f64u_add_slow

@[expose] def ext_f64u_mul : List (SigEntry × Nat) :=
  [(("f64u_msb64", [i64], [i64]), 0),
   (("f64u_round_pack", [i64, i64], [i64]), 32)]

@[expose] def ext_f64u_div : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_f64u_inv_u64 : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_f64u_from_u64 : List (SigEntry × Nat) := ext_f64u_round_pack

@[expose] def ext_f64s_add : List (SigEntry × Nat) :=
  [(("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_f64u_log10_u64 : List (SigEntry × Nat) := ext_f64u_mul

@[expose] def ext_kissat_nlogpown : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Float64

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Dimacs

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_skip_ws_comments", ["kissat_is_ws"]),
  ("kissat_skip_ws1", ["kissat_is_ws"]),
  ("kissat_read_nat", ["kissat_is_digit", "kissat_is_ws"]),
  ("kissat_parse_header", ["kissat_skip_ws_comments", "kissat_skip_ws1", "kissat_read_nat"]),
  ("kissat_next_lit", ["kissat_skip_ws_comments", "kissat_read_nat"]),
  ("kissat_check_model", ["kissat_skip_ws_comments"])
]

@[expose] def ext_kissat_check_model : List (SigEntry × Nat) :=
  [(("kissat_parse_header", [i64, i64, i64], [.bool]), 0),
   (("kissat_next_lit", [i64, i64], [i64]), 0)]

@[expose] def ext_kissat_skip_clause : List (SigEntry × Nat) :=
  [(("kissat_next_lit", [i64, i64], [i64]), 0)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Dimacs

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Limits

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_scale_delta_probe", ["f64u_to_u64", "f64u_add"]),
  ("kissat_update_smooth", ["f64u_add"]),
  ("kissat_scale_delta", ["f64u_to_u64", "f64u_add"]),
  ("kissat_elim_delta_ticks", ["kissat_max_u64"]),
  ("kissat_mark_added_literal", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_mode_state_init", ["kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_swap_averages", ["kissat_ext_set64", "kissat_ext_get64"])
]

@[expose] def ext_kissat_scale_delta_probe : List (SigEntry × Nat) :=
  [(("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_from_u64", [i64], [i64]), 16)]

@[expose] def ext_kissat_update_smooth : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_scale_delta : List (SigEntry × Nat) := ext_kissat_scale_delta_probe

@[expose] def ext_kissat_swap_averages : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0)]

@[expose] def ext : List (SigEntry × Nat) := ext_kissat_scale_delta_probe

end LeanQbe.T.Examples.Kissat.Build.Oracle.Limits

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Arena

open LeanQbe.T

@[expose] def plan : InlPlan := []

end LeanQbe.T.Examples.Kissat.Build.Oracle.Arena

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Watch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_defrag_vectors_impl", ["kissat_vector_sift"]),
  ("kissat_push_watch", ["kissat_push_watch_impl"]),
  ("kissat_delete_binary", ["kissat_remove_binary_watch"]),
  ("kissat_factor_flush_large", ["kissat_defrag_vectors"])
]

@[expose] def sigs_kissat_defrag_vectors_impl : List SigEntry :=
  [("kissat_vector_radix_sort", [i64, i64, i64, i64, i64, i64], [])]

@[expose] def sigs_kissat_push_watch_slow : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_push_watch_impl : List SigEntry :=
  [("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_defrag_vectors : List SigEntry := sigs_kissat_push_watch_slow

@[expose] def sigs_kissat_push_watch : List SigEntry := sigs_kissat_push_watch_impl

@[expose] def sigs_kissat_factor_flush_large : List SigEntry := sigs_kissat_push_watch_slow

end LeanQbe.T.Examples.Kissat.Build.Oracle.Watch

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Heap

open LeanQbe.T

@[expose] def plan : InlPlan := [("kissat_push_heap", ["kissat_bubble_up"])]

@[expose] def sigs_kissat_pop_heap : List SigEntry := [("kissat_bubble_down", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Heap

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_deactivate_variable", ["kissat_bubble_up"]),
  ("kissat_backtrack", ["kissat_update_target_and_best_phases"]),
  ("kissat_backtrack_after_conflict", ["kissat_update_target_and_best_phases"])
]

@[expose] def sigs_kissat_deactivate_variable : List SigEntry :=
  [("kissat_bubble_down", [i64, i32], [])]

@[expose] def sigs_kissat_assign_at_level : List SigEntry :=
  [("kissat_deactivate_variable", [i64, i32, i32], [])]

@[expose] def sigs_kissat_assign : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_backtrack_without_updating_phases : List SigEntry :=
  [("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs_kissat_backtrack : List SigEntry :=
  [("kissat_backtrack_without_updating_phases", [i64, i64], [])]

@[expose] def sigs_kissat_backtrack_after_conflict : List SigEntry := sigs_kissat_backtrack

@[expose] def sigs : List SigEntry :=
  [("kissat_bubble_down", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Clause

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_new_clause", ["kissat_allocate_clause", "kissat_pop_watch"])
]

@[expose] def sigs_kissat_new_clause : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], [])]

@[expose] def sigs_kissat_new_binary_clause_impl : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_new_binary_clause_raw : List SigEntry := sigs_kissat_new_clause

@[expose] def sigs_kissat_new_binary_clause : List SigEntry :=
  [("kissat_new_binary_clause_impl", [i64, i32, i32], [i64])]

@[expose] def sigs_kissat_assign_unit : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Clause

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_add_ticks", ["kissat_tiers_ensure_init"]),
  ("kissat_sync_tier_limits", ["kissat_tiers_ensure_init"]),
  ("kissat_compute_tier_limits_mode", ["kissat_tiers_ensure_init", "f64u_to_u64",
      "kissat_sync_tier_limits"]),
  ("kissat_update_tier_limits", ["kissat_compute_and_set_tier_limits",
      "kissat_tiers_ensure_init"]),
  ("kissat_record_glue_used", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier1_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_get_tier2_limit", ["kissat_tiers_ensure_init"]),
  ("kissat_delaying", ["kissat_tiers_ensure_init"]),
  ("kissat_bump_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_reduce_delay", ["kissat_tiers_ensure_init"]),
  ("kissat_get_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_set_watermark", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_init", ["kissat_tiers_ensure_init"]),
  ("kissat_decision_rate_update", ["kissat_decision_rate_init", "f64u_add"]),
  ("kissat_decision_rate_allow", ["kissat_tiers_ensure_init"])
]

@[expose] def ext_kissat_tiers_ensure_init : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def ext_kissat_add_ticks : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_sync_tier_limits : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_compute_tier_limits_mode : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_compute_and_set_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def ext_kissat_update_tier_limits : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("kissat_compute_tier_limits_mode", [i64, i64], []), 128)]

@[expose] def ext_kissat_record_glue_used : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_tier1_limit : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_tier2_limit : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_delaying : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_bump_delay : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_reduce_delay : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_get_watermark : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_set_watermark : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_decision_rate_init : List (SigEntry × Nat) := ext_kissat_tiers_ensure_init

@[expose] def ext_kissat_decision_rate_update : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48)]

@[expose] def ext_kissat_decision_rate_allow : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Tiers

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Bump

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_bump_variable", ["kissat_rescale_scores", "kissat_bubble_up", "f64u_add"]),
  ("kissat_bump_score_increment", ["kissat_rescale_scores"]),
  ("kissat_move_to_front", ["kissat_reassign_queue_stamps"]),
  ("kissat_sort_bump_queue", ["kissat_bump_queue_sift"]),
  ("kissat_bump_analyzed", ["kissat_bump_score_increment", "kissat_delaying",
      "kissat_reduce_delay", "kissat_bump_delay", "kissat_decision_rate_allow"])
]

@[expose] def ext_kissat_rescale_scores_impl : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_rescale_scores : List (SigEntry × Nat) :=
  [(("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def ext_kissat_bump_variable : List (SigEntry × Nat) :=
  [(("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def ext_kissat_bump_score_increment : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("kissat_rescale_scores_impl", [i64], []), 144)]

@[expose] def sigs_kissat_bump_analyzed : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("kissat_bump_variable", [i64, i32], []),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_rescale_scores_impl", [i64], []),
   ("kissat_sort_bump_queue", [i64, i64], []),
   ("kissat_move_to_front", [i64, i32], [])]

@[expose] def ext : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_add_slow", [i64, i64], [i64]), 48),
   (("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48)]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Bump

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Internal

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_calc_max_vars", ["kissat_fixed_bytes"]),
  ("kissat_init_state_impl", ["kissat_calc_extend_cap", "kissat_calc_scratch_cap",
      "kissat_fixed_bytes"]),
  ("kissat_init_workspace", ["kissat_init_state"]),
  ("kissat_classify", ["kissat_get_watermark4", "kissat_set_watermark4"])
]

@[expose] def sigs_kissat_init_arenas : List SigEntry := [("kissat_init_ptrs", [i64, i64, i64], [])]

@[expose] def sigs_kissat_init_state_impl : List SigEntry :=
  [("kissat_parse_header", [i64, i64, i64], [.bool]),
   ("kissat_calc_max_vars", [i64, i64, i64, i64], [i64]),
   ("kissat_init_arenas", [i64, i64, i64, i64], []),
   ("kissat_init_header", [i64, i64, i64, i64], []),
   ("kissat_zero_tables_part1", [i64], []),
   ("kissat_zero_tables_part2", [i64], [])]

@[expose] def sigs_kissat_init_state : List SigEntry :=
  [("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_init_workspace : List SigEntry :=
  [("kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs_kissat_init_fresh_variable : List SigEntry :=
  [("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_parse_header", [i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_mark_added_literal", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Internal

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_propagate_ignore_hot", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_add_ticks"]),
  ("kissat_search_propagate", ["kissat_propagate_watch_overflow", "kissat_get_watermark4",
      "kissat_ext_set64", "kissat_ext_get64"]),
  ("kissat_propagate_beyond_conflicts", ["kissat_propagate_watch_overflow",
      "kissat_get_watermark4", "kissat_add_ticks"])
]

@[expose] def sigs_kissat_propagate_watch_overflow : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_flush_delayed_slow : List SigEntry := sigs_kissat_propagate_watch_overflow

@[expose] def sigs_kissat_flush_delayed_watches : List SigEntry :=
  [("kissat_flush_delayed_slow", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_propagate_ignore_hot : List SigEntry :=
  [("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_flush_delayed_watches", [i64, i64], [.bool]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs_kissat_propagate_ignore : List SigEntry :=
  [("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_search_propagate : List SigEntry :=
  [("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_flush_delayed_watches", [i64, i64], [.bool]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_flush_delayed_slow", [i64, i64, i64], [.bool]),
   ("kissat_propagate_ignore_hot", [i64, i64], [i64])]

@[expose] def sigs_kissat_flush_trail : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_propagate_beyond_conflicts : List SigEntry :=
  sigs_kissat_propagate_ignore_hot

@[expose] def sigs : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.PropSearch

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Parse

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_parse_dimacs_body_impl", ["kissat_defrag_vectors", "kissat_skip_clause",
      "kissat_tumble_finish", "kissat_skip_ws_comments"])
]

@[expose] def sigs_kissat_activate_literal : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs_kissat_parse_clause : List SigEntry :=
  [("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_activate_literal", [i64, i32], []),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_parse_dimacs_body_impl : List SigEntry :=
  [("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_parse_clause", [i64, i64], [i64]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_parse_dimacs_body : List SigEntry :=
  [("kissat_parse_dimacs_body_impl", [i64, i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_mark_added_literal", [i64, i32], []),
   ("f64u_inv_u64", [i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_next_lit", [i64, i64], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Parse

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Collect

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_rewatch_clauses_range", ["kissat_collect_lit_rank", "kissat_push_watch_impl"]),
  ("kissat_watch_large_clauses", ["kissat_collect_lit_rank", "kissat_arena_next",
      "kissat_push_watch_impl"]),
  ("kissat_flush_elim_large_clauses", ["kissat_arena_next"]),
  ("kissat_flush_binary_watches_impl", ["kissat_defrag_vectors"]),
  ("kissat_sparse_sweep_clause", ["kissat_pop_watch"]),
  ("kissat_rewatch_arena", ["kissat_rewatch_arena_impl"]),
  ("kissat_move_redundant_buffered", ["kissat_move_redundant_pass2"]),
  ("kissat_sparse_collect_impl", ["kissat_arena_next", "kissat_sparse_sweep_clause"]),
  ("kissat_dense_collect", ["kissat_arena_next"]),
  ("kissat_mark_reason_clauses", ["kissat_mark_reason_clauses_impl"])
]

@[expose] def sigs_kissat_flush_binary_watches_range : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_rewatch_clauses_range : List SigEntry :=
  [("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_rewatch_arena_impl : List SigEntry :=
  [("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_watch_large_clauses : List SigEntry := sigs_kissat_rewatch_clauses_range

@[expose] def sigs_kissat_flush_large_connected : List SigEntry :=
  [("kissat_factor_flush_large", [i64], [])]

@[expose] def sigs_kissat_flush_large_watches_dedup : List SigEntry :=
  sigs_kissat_flush_binary_watches_range

@[expose] def sigs_kissat_flush_binary_watches_impl : List SigEntry :=
  sigs_kissat_flush_binary_watches_range

@[expose] def sigs_kissat_flush_binary_watches : List SigEntry :=
  [("kissat_flush_binary_watches_impl", [i64], [])]

@[expose] def sigs_kissat_sparse_sweep_clause : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_rewatch_arena : List SigEntry := sigs_kissat_rewatch_arena_impl

@[expose] def sigs_kissat_move_redundant_clauses_to_end : List SigEntry :=
  [("kissat_move_redundant_buffered", [i64, i64, i64, i64], [])]

@[expose] def sigs_kissat_sparse_collect_impl : List SigEntry :=
  [("kissat_flush_binary_watches_range", [i64, i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_sparse_collect_reduce : List SigEntry :=
  [("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs_kissat_sparse_collect : List SigEntry := sigs_kissat_sparse_collect_reduce

@[expose] def sigs : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Collect

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Compact

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_compacting", ["f64u_to_u64"]),
  ("kissat_compact_arena", ["kissat_arena_next"]),
  ("kissat_compact_queue", ["kissat_compact_queue_sift"]),
  ("kissat_compact", ["kissat_defrag_vectors", "kissat_rewatch_arena",
      "kissat_mark_reason_clauses_impl"])
]

@[expose] def ext_kissat_compacting : List (SigEntry × Nat) :=
  [(("f64u_div", [i64, i64], [i64]), 80),
   (("f64u_from_u64", [i64], [i64]), 16),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def sigs_kissat_compact_flush_trail : List SigEntry :=
  [("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_compact_arena : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_compact_heap : List SigEntry := [("kissat_push_heap", [i64, i32], [])]

@[expose] def sigs_kissat_compact : List SigEntry :=
  [("kissat_compact_flush_trail", [i64], [i64]),
   ("kissat_compact_assign_map", [i64], [i64]),
   ("kissat_compact_record_extend", [i64, i64, i64], [.bool]),
   ("kissat_compact_binaries", [i64, i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_compact_arena", [i64, i64], [i64]),
   ("kissat_compact_variables", [i64, i64, i64], []),
   ("kissat_compact_queue", [i64, i64], []),
   ("kissat_compact_heap", [i64, i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs : List SigEntry :=
  [("f64u_div", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Compact

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reducible_sift", ["kissat_reducible_less"]),
  ("kissat_sort_reducibles", ["kissat_reducible_sift"]),
  ("kissat_reduce", ["kissat_sparse_collect_reduce", "kissat_compute_and_set_tier_limits",
      "f64u_to_u64", "kissat_isqrt", "kissat_arena_next", "kissat_classify",
      "kissat_mark_reason_clauses"]),
  ("kissat_reduce_purge", ["kissat_sparse_collect", "kissat_dec_clause_count",
      "kissat_arena_next", "kissat_mark_reason_clauses"])
]

@[expose] def sigs_kissat_reduce : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_compacting", [i64], [.bool]),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("kissat_sort_reducibles", [i64, i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], [])]

@[expose] def sigs_kissat_reduce_purge : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_compacting", [i64], [.bool]),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_compact", [i64], [i64]),
   ("kissat_set_watermark", [i64, i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reduce

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_analyze_reason", ["kissat_record_glue_used", "kissat_analyze_literal"]),
  ("kissat_large_on_the_fly_strengthen", ["kissat_defrag_vectors"]),
  ("kissat_binary_on_the_fly_strengthen", ["kissat_defrag_vectors", "kissat_dec_clause_count",
      "kissat_arena_next"]),
  ("kissat_deduce_first_uip_clause", ["kissat_analyze_literal", "kissat_on_the_fly_subsume"])
]

@[expose] def ext_kissat_analyze_reason : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0)]

@[expose] def sigs_kissat_large_on_the_fly_strengthen : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], [])]

@[expose] def sigs_kissat_binary_on_the_fly_strengthen : List SigEntry :=
  sigs_kissat_large_on_the_fly_strengthen

@[expose] def sigs_kissat_deduce_first_uip_clause : List SigEntry :=
  [("kissat_analyze_reason", [i64, i32, i32], [.bool]),
   ("kissat_reset_analyzed", [i64], []),
   ("kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool]),
   ("kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_mark_added_literal", [i64, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Deduce

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_minimize_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_lower_literal", ["kissat_minimize_mark"]),
  ("kissat_shrink_block", ["kissat_minimize_mark"]),
  ("kissat_shrink_and_minimize_impl", ["kissat_minimize_mark"])
]

@[expose] def sigs_kissat_shrink_lower_literal : List SigEntry :=
  [("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool])]

@[expose] def sigs_kissat_shrink_block : List SigEntry :=
  [("kissat_shrink_lower_literal", [i64, i32, i32], [.bool])]

@[expose] def sigs_kissat_shrink_and_minimize_impl : List SigEntry :=
  [("kissat_sort_deduced_clause", [i64], []),
   ("kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool]),
   ("kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Minimize

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Learn

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_one_literal_on_conflict_level", ["kissat_defrag_vectors",
      "kissat_determine_new_level"]),
  ("kissat_learn_clause", ["kissat_defrag_vectors", "kissat_determine_new_level"])
]

@[expose] def sigs_kissat_one_literal_on_conflict_level : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_learn_clause : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_reduce_purge", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_eagerly_subsume_last_learned", [i64, i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack_after_conflict", [i64, i64], []),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_unwatch_large", [i64, i32, i32], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_reduce", [i64, .bool], [i64]),
   ("kissat_new_clause", [i64, i32, i32, .bool], [i64]),
   ("kissat_reduce_purge", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Learn

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_analyze_failed_literal", ["kissat_tick_reluctant"]),
  ("kissat_analyze_reason_side_literals", ["kissat_delaying", "kissat_reduce_delay",
      "kissat_bump_delay", "kissat_decision_rate_allow"]),
  ("kissat_analyze_core", ["kissat_update_tier_limits", "kissat_tick_reluctant"])
]

@[expose] def sigs_kissat_analyze_failed_literal : List SigEntry :=
  [("kissat_reset_analyzed", [i64], []),
   ("kissat_backtrack_without_updating_phases", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_bump_analyzed", [i64, .bool], []),
   ("kissat_update_smooth", [i64, i64], [])]

@[expose] def sigs_kissat_restore_bump_analyzed_mode : List SigEntry :=
  [("kissat_bump_analyzed", [i64, .bool], []),
   ("kissat_reset_analyzed", [i64], [])]

@[expose] def ext_kissat_analyze_reason_side_literals : List (SigEntry × Nat) :=
  [(("kissat_tiers_init", [i64], []), 0),
   (("f64u_sub", [i64, i64], [i64]), 48),
   (("f64u_div", [i64, i64], [i64]), 80)]

@[expose] def sigs_kissat_analyze_core : List SigEntry :=
  [("kissat_one_literal_on_conflict_level", [i64], [i64]),
   ("kissat_deduce_first_uip_clause", [i64], [i64]),
   ("kissat_shrink_and_minimize_impl", [i64], [i64]),
   ("kissat_analyze_reason_side_literals", [i64], []),
   ("kissat_update_smooth", [i64, i64], []),
   ("kissat_learn_clause", [i64, i64], [i64]),
   ("kissat_reset_analyzed", [i64], []),
   ("kissat_bump_analyzed", [i64, .bool], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("kissat_restore_bump_analyzed_mode", [i64, .bool], []),
   ("kissat_analyze_failed_literal", [i64], [i64])]

@[expose] def sigs_kissat_analyze : List SigEntry :=
  [("kissat_analyze_core", [i64], [i64]),
   ("kissat_decision_rate_update", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_reset_analyzed", [i64], []),
   ("kissat_backtrack_without_updating_phases", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_bump_analyzed", [i64, .bool], []),
   ("kissat_update_smooth", [i64, i64], []),
   ("kissat_tiers_init", [i64], []),
   ("f64u_sub", [i64, i64], [i64]),
   ("f64u_div", [i64, i64], [i64]),
   ("kissat_one_literal_on_conflict_level", [i64], [i64]),
   ("kissat_deduce_first_uip_clause", [i64], [i64]),
   ("kissat_shrink_and_minimize_impl", [i64], [i64]),
   ("kissat_learn_clause", [i64, i64], [i64]),
   ("kissat_compute_tier_limits_mode", [i64, i64], []),
   ("kissat_decision_rate_update", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Analyze

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Decide

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_next_random_decision_level", ["kissat_lcg_next", "kissat_ext_set64",
      "kissat_ext_get64", "f64u_to_u64"]),
  ("kissat_decide_core", ["kissat_next_random_decision", "kissat_assign"]),
  ("kissat_decide", ["kissat_decision_rate_init", "kissat_decide_core"])
]

@[expose] def sigs_kissat_next_decision_variable : List SigEntry :=
  [("kissat_pop_heap", [i64], [i64])]

@[expose] def ext_kissat_next_random_decision_level : List (SigEntry × Nat) :=
  [(("kissat_mode_state_init", [i64], []), 0),
   (("f64u_log10_u64", [i64], [i64]), 64),
   (("f64u_mul", [i64, i64], [i64]), 80)]

@[expose] def ext_kissat_next_random_decision : List (SigEntry × Nat) :=
  [(("kissat_next_random_decision_level", [i64, i64], [i64]), 128)]

@[expose] def sigs_kissat_decide_core : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_decide : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_tiers_init", [i64], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_pop_heap", [i64], [i64]),
   ("kissat_mode_state_init", [i64], []),
   ("f64u_log10_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_tiers_init", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Decide

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Restart

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_restarting", ["kissat_ilog10"]),
  ("kissat_switch_search_mode", ["kissat_ilog10", "kissat_get_watermark4", "kissat_ext_set64",
      "kissat_ext_get64", "kissat_set_watermark4", "f64u_to_u64", "kissat_sync_tier_limits",
      "kissat_decision_rate_init", "kissat_bubble_up"])
]

@[expose] def ext_kissat_restarting : List (SigEntry × Nat) :=
  [(("f64u_mul", [i64, i64], [i64]), 80),
   (("f64u_sub", [i64, i64], [i64]), 48)]

@[expose] def sigs_kissat_restart : List SigEntry :=
  [("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_switch_search_mode : List SigEntry :=
  [("kissat_nlogpown", [i64, i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_bubble_down", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_swap_averages", [i64, i64, i64], []),
   ("f64u_log10_u64", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("f64u_mul", [i64, i64], [i64]),
   ("f64u_sub", [i64, i64], [i64]),
   ("kissat_next_random_decision_level", [i64, i64], [i64]),
   ("kissat_next_decision_variable", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_nlogpown", [i64, i64], [i64]),
   ("kissat_bubble_down", [i64, i32], []),
   ("kissat_push_heap", [i64, i32], []),
   ("kissat_tiers_init", [i64], []),
   ("kissat_swap_averages", [i64, i64, i64], []),
   ("f64u_log10_u64", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Restart

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Extend

open LeanQbe.T

@[expose] def plan : InlPlan := []

@[expose] def sigs_kissat_extend : List SigEntry :=
  [("kissat_extend_stack", [i64], []),
   ("kissat_unpermute_model", [i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Extend

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_lucky_scan", ["kissat_assign"]),
  ("kissat_lucky_polar", ["kissat_arena_next"]),
  ("kissat_lucky", ["kissat_assign"])
]

@[expose] def sigs_kissat_lucky_scan : List SigEntry :=
  [("kissat_lucky_order", [i64], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

@[expose] def sigs_kissat_lucky : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_lucky_polar", [i64], [i64]),
   ("kissat_lucky_scan", [i64, .bool, .bool], [i64]),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_analyze", [i64], [i64]),
   ("kissat_backtrack", [i64, i64], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky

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
