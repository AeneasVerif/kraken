module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Dense

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_enter_dense_mode_opts", ["kissat_sparse_collect", "kissat_flush_binary_watches",
      "kissat_arena_next"]),
  ("kissat_resume_sparse_nosort", ["kissat_flush_large_connected"]),
  ("kissat_resume_sparse_mode", ["kissat_flush_large_connected"]),
  ("kissat_dense_propagate_literal", ["kissat_dec_clause_count"]),
  ("kissat_dense_flush_units", ["kissat_dense_propagate", "kissat_dec_clause_count"])
]

@[expose] def sigs_kissat_enter_dense_mode_opts : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64])]

@[expose] def sigs_kissat_enter_dense_mode_extended : List SigEntry :=
  [("kissat_enter_dense_mode_opts", [i64, .bool, .bool], [.bool])]

@[expose] def sigs_kissat_enter_dense_mode_cong : List SigEntry :=
  sigs_kissat_enter_dense_mode_extended

@[expose] def sigs_kissat_enter_dense_mode : List SigEntry := sigs_kissat_enter_dense_mode_extended

@[expose] def sigs_kissat_resume_sparse_nosort : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_resume_sparse_mode : List SigEntry :=
  [("kissat_factor_flush_large", [i64], []),
   ("kissat_flush_elim_large_clauses", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs_kissat_dense_propagate_literal : List SigEntry :=
  [("kissat_assign_at_level", [i64, i32, i32, i32], [])]

@[expose] def sigs_kissat_dense_propagate : List SigEntry :=
  [("kissat_dense_propagate_literal", [i64, i32], [.bool])]

@[expose] def sigs_kissat_dense_flush_units : List SigEntry := sigs_kissat_dense_propagate

@[expose] def sigs : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_flush_trail", [i64], [i64]),
   ("kissat_flush_large_watches_dedup", [i64], []),
   ("kissat_flush_binary_watches_impl", [i64], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_sparse_collect_impl", [i64, .bool], [i64]),
   ("kissat_factor_flush_large", [i64], []),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_elim_large_clauses", [i64], []),
   ("kissat_assign_at_level", [i64, i32, i32, i32], [])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Dense
