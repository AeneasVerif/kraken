module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Compact

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_compacting", ["f64u_to_u64"]),
  ("kissat_compact_arena", ["kissat_arena_next"]),
  ("kissat_compact_queue", ["kissat_compact_queue_sift"]),
  ("kissat_compact", ["kissat_defrag_vectors", "kissat_rewatch_arena",
      "kissat_mark_reason_clauses_impl"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Compact
