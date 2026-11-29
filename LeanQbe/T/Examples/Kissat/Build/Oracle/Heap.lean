module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Heap

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_push_heap", ["kissat_bubble_up"]),
  ("kissat_pop_heap", ["kissat_bubble_down"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Heap
