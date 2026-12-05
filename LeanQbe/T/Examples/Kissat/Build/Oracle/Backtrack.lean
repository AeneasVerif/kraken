module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_deactivate_variable", ["kissat_bubble_up", "kissat_bubble_down"]),
  ("kissat_assign", ["kissat_assign_at_level"]),
  ("kissat_backtrack_without_updating_phases", ["kissat_push_heap"]),
  ("kissat_backtrack", ["kissat_update_target_and_best_phases"]),
  ("kissat_backtrack_after_conflict", ["kissat_update_target_and_best_phases"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Backtrack
