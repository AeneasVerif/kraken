module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Gates

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_eliminate_variable_score", ["kissat_count_watches"]),
  ("kissat_elim_heap_push", ["kissat_elim_heap_up", "kissat_elim_heap_down"]),
  ("kissat_bve_elim_clause", ["kissat_dec_clause_count"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Gates
