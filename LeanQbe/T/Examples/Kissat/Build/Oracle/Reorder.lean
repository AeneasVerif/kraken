module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_reorder_impl", ["kissat_rescale_scores", "kissat_arena_next", "kissat_bubble_up",
      "f64u_add", "kissat_reorder_sift", "kissat_move_to_front"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Reorder
