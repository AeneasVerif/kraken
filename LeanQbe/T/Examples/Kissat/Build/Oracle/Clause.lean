module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Clause

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_new_clause", ["kissat_allocate_clause", "kissat_pop_watch"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Clause
