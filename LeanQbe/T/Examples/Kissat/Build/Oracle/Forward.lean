module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Forward

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_forward_flush_large", ["kissat_defrag_vectors"]),
  ("kissat_forward_dense_roundtrip", ["kissat_flush_binary_watches", "kissat_push_watch"]),
  ("kissat_forward_reconnect_irredundant", ["kissat_arena_next", "kissat_push_watch"]),
  ("kissat_forward_scan_literal", ["kissat_count_occurrences"]),
  ("kissat_forward_check_clause", ["kissat_new_binary_clause", "kissat_dense_flush_units"]),
  ("kissat_forward_connect_subsumer", ["kissat_count_occurrences", "kissat_push_watch"]),
  ("kissat_forward_collect_and_sort", ["kissat_arena_next"]),
  ("kissat_forward_subsume_during_elimination", ["kissat_dense_flush_units",
      "kissat_arena_next"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Forward
