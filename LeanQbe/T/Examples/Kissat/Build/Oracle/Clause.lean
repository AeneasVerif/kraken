module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Clause

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_new_clause", ["kissat_allocate_clause", "kissat_pop_watch", "kissat_push_watch"]),
  ("kissat_new_binary_clause_impl", ["kissat_assign_at_level", "kissat_push_watch"]),
  ("kissat_new_binary_clause_raw", ["kissat_push_watch"]),
  ("kissat_assign_unit", ["kissat_assign_at_level"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Clause
