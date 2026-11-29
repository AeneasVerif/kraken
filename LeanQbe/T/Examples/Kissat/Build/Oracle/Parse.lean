module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Parse

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_activate_literal", ["kissat_push_heap"]),
  ("kissat_parse_clause", ["kissat_assign_at_level"]),
  ("kissat_parse_dimacs_body_impl", ["kissat_search_propagate", "kissat_defrag_vectors",
      "kissat_skip_clause", "kissat_tumble_finish", "kissat_skip_ws_comments"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Parse
