module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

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
