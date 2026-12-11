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
  ("kissat_sparse_sweep_clause", ["kissat_pop_watch"]),
  ("kissat_rewatch_arena", ["kissat_rewatch_arena_impl"]),
  ("kissat_move_redundant_buffered", ["kissat_move_redundant_pass2"]),
  ("kissat_sparse_collect_impl", ["kissat_arena_next", "kissat_sparse_sweep_clause"]),
  ("kissat_dense_collect", ["kissat_arena_next"]),
  ("kissat_mark_reason_clauses", ["kissat_mark_reason_clauses_impl"])
]

@[expose] def sigs_kissat_flush_binary_watches_range : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], [])]

@[expose] def sigs_kissat_rewatch_clauses_range : List SigEntry :=
  [("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool])]

@[expose] def sigs_kissat_rewatch_arena_impl : List SigEntry :=
  [("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_watch_large_clauses : List SigEntry := sigs_kissat_rewatch_clauses_range

@[expose] def sigs_kissat_flush_large_connected : List SigEntry :=
  [("kissat_factor_flush_large", [i64], [])]

@[expose] def sigs_kissat_flush_large_watches_dedup : List SigEntry :=
  sigs_kissat_flush_binary_watches_range

@[expose] def sigs_kissat_flush_binary_watches_impl : List SigEntry :=
  sigs_kissat_flush_binary_watches_range

@[expose] def sigs_kissat_flush_binary_watches : List SigEntry :=
  [("kissat_flush_binary_watches_impl", [i64], [])]

@[expose] def sigs_kissat_sparse_sweep_clause : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_rewatch_arena : List SigEntry := sigs_kissat_rewatch_arena_impl

@[expose] def sigs_kissat_move_redundant_clauses_to_end : List SigEntry :=
  [("kissat_move_redundant_buffered", [i64, i64, i64, i64], [])]

@[expose] def sigs_kissat_sparse_collect_impl : List SigEntry :=
  [("kissat_flush_binary_watches_range", [i64, i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], []),
   ("kissat_move_redundant_clauses_to_end", [i64, i64, i64], []),
   ("kissat_rewatch_clauses_range", [i64, i64, i64], [.bool])]

@[expose] def sigs_kissat_sparse_collect_reduce : List SigEntry :=
  [("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs_kissat_sparse_collect : List SigEntry := sigs_kissat_sparse_collect_reduce

@[expose] def sigs : List SigEntry :=
  [("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_push_watch_slow", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Collect
