module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_determine_representatives", ["kissat_tarjan_pop_scc"]),
  ("kissat_substitute_eliminate_vars", ["kissat_search_propagate", "kissat_weaken_binary"]),
  ("kissat_substitute_binaries", ["kissat_new_binary_clause"]),
  ("kissat_substitute_clauses", ["kissat_new_binary_clause", "kissat_arena_next"]),
  ("kissat_substitute", ["kissat_sparse_collect", "kissat_search_propagate"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute
