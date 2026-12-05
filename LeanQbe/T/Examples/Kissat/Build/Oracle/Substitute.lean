module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_determine_representatives", ["kissat_tarjan_pop_scc"]),
  ("kissat_substitute_eliminate_vars", ["kissat_weaken_binary"]),
  ("kissat_substitute_binaries", ["kissat_defrag_vectors", "kissat_push_watch"]),
  ("kissat_substitute_clauses", ["kissat_arena_next"]),
  ("kissat_substitute", ["kissat_get_watermark4", "kissat_set_watermark4",
      "kissat_get_watermark", "f64u_to_u64", "kissat_flush_trail"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute
