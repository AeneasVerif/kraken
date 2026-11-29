module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Learn

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_one_literal_on_conflict_level", ["kissat_defrag_vectors",
      "kissat_determine_new_level", "kissat_assign_at_level", "kissat_push_watch"]),
  ("kissat_learn_clause", ["kissat_defrag_vectors", "kissat_determine_new_level",
      "kissat_assign_at_level"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Learn
