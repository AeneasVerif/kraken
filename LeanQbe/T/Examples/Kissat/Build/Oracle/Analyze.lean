module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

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
