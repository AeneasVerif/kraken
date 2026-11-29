module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Dense

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_enter_dense_mode_extended", ["kissat_sparse_collect",
      "kissat_flush_binary_watches", "kissat_search_propagate", "kissat_flush_trail",
      "kissat_arena_next", "kissat_push_watch"]),
  ("kissat_resume_sparse_nosort", ["kissat_sparse_collect", "kissat_search_propagate"]),
  ("kissat_resume_sparse_mode", ["kissat_sort_binary_watches"]),
  ("kissat_dense_propagate_literal", ["kissat_assign_at_level"]),
  ("kissat_watch_large_clauses", ["kissat_collect_lit_rank", "kissat_arena_next",
      "kissat_push_watch_impl"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Dense
