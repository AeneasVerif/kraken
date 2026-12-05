module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Compact

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_compacting", ["f64u_to_u64"]),
  ("kissat_compact_flush_trail", ["kissat_flush_trail"]),
  ("kissat_compact_mark_live", ["kissat_arena_next"]),
  ("kissat_compact_arena", ["kissat_arena_next", "kissat_push_watch"]),
  ("kissat_compact_queue", ["kissat_compact_queue_sift"]),
  ("kissat_compact_heap", ["kissat_push_heap"]),
  ("kissat_compact", ["kissat_defrag_vectors", "kissat_rewatch_arena",
      "kissat_mark_reason_clauses_impl", "kissat_compact_assign_map"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Compact
