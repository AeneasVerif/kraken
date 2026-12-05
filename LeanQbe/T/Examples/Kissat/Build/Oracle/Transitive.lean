module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_transitive_reduce_literal", ["kissat_add_ticks", "kissat_remove_binary_watch"]),
  ("kissat_transitive_sort_candidates", ["kissat_transitive_less"]),
  ("kissat_transitive_reduction", ["kissat_defrag_vectors", "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive
