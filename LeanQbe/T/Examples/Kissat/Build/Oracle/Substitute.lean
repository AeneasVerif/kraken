module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_determine_representatives", ["kissat_tarjan_pop_scc"]),
  ("kissat_substitute_eliminate_vars", ["kissat_weaken_binary"]),
  ("kissat_substitute_binaries", ["kissat_defrag_vectors"]),
  ("kissat_substitute_clauses", ["kissat_arena_next"]),
  ("kissat_substitute", ["kissat_get_watermark4", "kissat_set_watermark4",
      "kissat_get_watermark", "f64u_to_u64"])
]

@[expose] def sigs_kissat_substitute_eliminate_vars : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], [])]

@[expose] def sigs_kissat_substitute_binaries : List SigEntry :=
  [("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_substitute_clauses : List SigEntry :=
  [("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64])]

@[expose] def sigs_kissat_substitute : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_tiers_init", [i64], []),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_determine_representatives", [i64], [i64]),
   ("kissat_substitute_eliminate_vars", [i64, i64], [.bool]),
   ("kissat_substitute_binaries", [i64], [.bool]),
   ("kissat_substitute_clauses", [i64], [.bool]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_deactivate_variable", [i64, i32, i32], []),
   ("kissat_push_watch", [i64, i32, i32, i32, i32], [.bool]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_new_binary_clause_raw", [i64, i32, i32], [i64]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_tiers_init", [i64], []),
   ("f64u_from_u64", [i64], [i64]),
   ("f64u_mul", [i64, i64], [i64]),
   ("kissat_watch_large_clauses", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Substitute
