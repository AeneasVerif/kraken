module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Bump

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_bump_variable", ["kissat_rescale_scores", "kissat_bubble_up", "f64u_add"]),
  ("kissat_bump_score_increment", ["kissat_rescale_scores"]),
  ("kissat_move_to_front", ["kissat_reassign_queue_stamps"]),
  ("kissat_sort_bump_queue", ["kissat_bump_queue_sift"]),
  ("kissat_bump_analyzed", ["kissat_bump_score_increment", "kissat_delaying",
      "kissat_reduce_delay", "kissat_bump_delay", "kissat_decision_rate_allow",
      "kissat_bump_variable", "kissat_move_to_front"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Bump
