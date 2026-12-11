module

public import LeanQbe.T.InlinePlan

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive

open LeanQbe.T

@[expose] def plan : InlPlan := [
  ("kissat_transitive_reduce_literal", ["kissat_add_ticks", "kissat_remove_binary_watch"]),
  ("kissat_transitive_sort_candidates", ["kissat_transitive_less"]),
  ("kissat_transitive_reduction", ["kissat_defrag_vectors"])
]

@[expose] def sigs_kissat_transitive_reduce_literal : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool])]

@[expose] def sigs_kissat_transitive_reduction : List SigEntry :=
  [("kissat_backtrack", [i64, i64], []),
   ("kissat_prioritize_binaries", [i64], [.bool]),
   ("kissat_transitive_sort_candidates", [i64, i64], []),
   ("kissat_transitive_reduce_literal", [i64, i32, .bool], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

@[expose] def sigs : List SigEntry :=
  [("kissat_tiers_init", [i64], []),
   ("kissat_assign_unit", [i64, i32], [.bool]),
   ("kissat_backtrack", [i64, i64], []),
   ("kissat_prioritize_binaries", [i64], [.bool]),
   ("kissat_search_propagate", [i64], [i64]),
   ("kissat_defrag_vectors_impl", [i64], []),
   ("kissat_flush_trail", [i64], [i64])]

end LeanQbe.T.Examples.Kissat.Build.Oracle.Transitive
