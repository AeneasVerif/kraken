module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Decide

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_next_decision_variable", ["kissat_pop_heap"]),
  ("kissat_next_random_decision_level", ["kissat_lcg_next", "kissat_ext_set64",
      "kissat_ext_get64", "f64u_to_u64"]),
  ("kissat_decide_core", ["kissat_next_random_decision", "kissat_assign"]),
  ("kissat_decide", ["kissat_decision_rate_init", "kissat_decide_core"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Decide
