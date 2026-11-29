module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_lucky_scan", ["kissat_search_propagate", "kissat_analyze", "kissat_assign"]),
  ("kissat_lucky_polar", ["kissat_arena_next"]),
  ("kissat_lucky", ["kissat_search_propagate", "kissat_assign"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Lucky
