module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Collect

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_rewatch_clauses_range", ["kissat_collect_lit_rank", "kissat_push_watch_impl"]),
  ("kissat_watch_large_clauses", ["kissat_collect_lit_rank", "kissat_arena_next",
      "kissat_push_watch_impl"]),
  ("kissat_flush_elim_large_clauses", ["kissat_arena_next"]),
  ("kissat_flush_binary_watches_impl", ["kissat_defrag_vectors"]),
  ("kissat_sparse_sweep_clause", ["kissat_pop_watch", "kissat_assign_at_level",
      "kissat_push_watch"]),
  ("kissat_rewatch_arena", ["kissat_rewatch_arena_impl"]),
  ("kissat_move_redundant_buffered", ["kissat_move_redundant_pass2"]),
  ("kissat_sparse_collect_impl", ["kissat_arena_next"]),
  ("kissat_dense_collect", ["kissat_arena_next"]),
  ("kissat_mark_reason_clauses", ["kissat_mark_reason_clauses_impl"])
]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Collect
